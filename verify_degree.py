"""Exact verification by ternary labelled digraphs and orbit summation.

The data format extends the sixth-order certificates of Nakamoto Umaru
and of Peiwei Wu and Qian Peng. Their flag identifiers are retained.
The parameters, multipliers and square factors were changed. See NOTICE.
The prior parameter is used only as a numerical relaxation of the target.
This verifier uses the standard library only.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path
import json
import sys


def check(ok, error="malformed input"):
    if not ok:
        raise ValueError(error)


def fraction(pair):
    x, y = pair
    check(type(x) is int and type(y) is int and y > 0)
    return Q(x, y)


# Internally the digits indexed by the highest endpoint are contiguous.
def idx(i, j):
    return j * (j - 1) // 2 + i


def digit(g, i, j):
    if i < j:
        return (g // 3 ** idx(i, j)) % 3
    if j < i:
        return (-(g // 3 ** idx(j, i))) % 3
    return 0


def field(x, i, j):
    if i < j:
        return x * 3 ** idx(i, j)
    return (-x % 3) * 3 ** idx(j, i)


def permute(g, p):
    return sum(
        field(digit(g, i, j), p[i], p[j]) for i, j in combinations(range(len(p)), 2)
    )


@lru_cache(None)
def bases(n):
    if n == 0:
        return (0,)
    return tuple(
        g + 3 ** idx(0, n - 1) * k for g in bases(n - 1) for k in columns(g, n - 1)
    )


def columns(g, n):
    for k, c in enumerate(product(range(3), repeat=n)):
        # Product changes its last entry fastest.
        a = c[::-1]
        if not any(
            a[i] == 2 and a[j] == 1 and digit(g, i, j) == 1
            for i in range(n)
            for j in range(n)
        ):
            yield k


def representatives():
    # Delete the last vertex. Induction provides all smaller unlabelled cases.
    # For the final step a bit vector records all labelled versions already seen.
    smaller = {min(permute(g, p) for p in permutations(range(5))) for g in bases(5)}
    check(len(bases(5)) == 30535 and len(smaller) == 317)
    seen = bytearray(3**15)
    maps = tuple(permutations(range(6)))
    look = []
    for k in (0, 5, 10):
        look.append([tuple(permute(g * 3**k, p) for p in maps) for g in range(3**5)])
    count = 0
    for a in sorted(smaller):
        A = look[0][a % 243]
        B = look[1][a // 243]
        half = tuple(x + y for x, y in zip(A, B))
        for k in columns(a, 5):
            g = a + 59049 * k
            if seen[g]:
                continue
            orbit = {x + y for x, y in zip(half, look[2][k])}
            check(len(orbit) > 0 and 720 % len(orbit) == 0)
            for z in orbit:
                check(not seen[z], "overlapping orbits")
                seen[z] = 1
            count += 1
            yield orbit
    check(count == 6583 and sum(seen) == 4168935, "incomplete graph count")


def decode(label, n):
    check(type(label) is int and label >= 0)
    ans = 0
    for i, j in combinations(range(n), 2):
        label, d = divmod(label, 4)
        check(d < 3, "digon")
        ans += field(d, i, j)
    check(label == 0)
    return ans


def ordered(f, k, n):
    return {permute(f, tuple(range(k)) + p) for p in permutations(range(k, n))}


def prepare(data):
    c = fraction(data["target"])
    b = fraction(data["prior"])
    alpha = fraction(data["alpha"])
    D = data["scale"]
    check(data["n"] == 6 and type(D) is int and D > 0)

    check(0 < c <= b < Q(1, 2) and 0 < alpha <= 1)
    check(
        c == Q(3377, 10000) and b == Q(33793, 100000) and alpha == Q(2, 5),
        "wrong parameters",
    )
    check(D == 10**24 and len(data["terms"]) == 97, "wrong scale or record count")

    den = lcm(c.denominator, b.denominator, alpha.denominator)
    for t in data["terms"]:
        r = fraction(t[4])
        den = lcm(
            den, (r * r).denominator, (2 * r * c).denominator, (2 * r).denominator
        )
    linear = defaultdict(lambda: defaultdict(int))
    squares = defaultdict(lambda: defaultdict(int))
    # A different conditional score is tabulated for each number of
    # active roots. The constant term is shared.
    for op, k, o, l, rt, labels, rows in data["terms"]:
        check(op in ("d", "i", "I", "c", "C", "S"))
        check(all(type(i) is int for i in (k, o, l)) and 0 <= o <= k <= l <= 5)
        r = fraction(rt)
        sq = op.isupper()
        depth = {"d": 1, "i": 1, "c": 2, "s": 0}[op.lower()]
        check((2 * l - k if sq else l) + depth == 6)
        check((0 < r <= 1) if depth == 2 else r == 0)
        check(labels and rows)
        if op == "d":
            check(k == o == 1)
        ids = [decode(f, l) for f in labels]
        root = ids[0] % 3 ** idx(0, k)
        if op.lower() in ("i", "c"):
            check(
                o > 0
                and any(
                    all(i == j or digit(root, i, j) == 1 for i in range(o))
                    for j in range(k)
                ),
                "no witness",
            )
        fields = [ordered(z, k, l) for z in ids]
        check(all(z % 3 ** idx(0, k) == root for z in ids), "inconsistent roots")
        check(sum(map(len, fields)) == len(set.union(*fields)))
        check(all(type(w) is int for row in rows for w in row))
        m = len(ids)
        if sq:
            check(all(row[0] == 1 and len(row) == 1 + m for row in rows))
            table = [
                [
                    sum(row[0] * row[i + 1] * row[j + 1] for row in rows)
                    for j in range(m)
                ]
                for i in range(m)
            ]
        else:
            check(len(rows) == 1 and len(rows[0]) == m)
            check(op == "d" or min(rows[0]) >= 0, "negative linear multiplier")
        # A pattern code uses only the digits tested by this record.
        left = tuple(range(l))
        right = tuple(range(k)) + tuple(range(l, 2 * l - k))
        inspected = set(combinations(left, 2))
        if sq:
            inspected.update(combinations(right, 2))
        mask = tuple(sorted(idx(i, j) for i, j in inspected))

        def add(code, v):
            if not v:
                return

            def put(term, q):
                z = den * q
                check(z.denominator == 1)
                linear[(mask, code)][term] += v * int(z)

            if op == "S":
                squares[mask][code] += v * den
            elif op == "d":
                put("a", -c)
                put("d", Q(1))
            elif op.lower() == "i":
                put("a", -c)
                put(("R", o), Q(1))
                put(("U", o), b)
            else:
                put("a", r * r - 2 * r * c)
                put(("T", o), 2 * r)
                put(("M", o), alpha)

        for i, L in enumerate(fields):
            if not sq:
                for x in L:
                    add(x, rows[0][i])
            else:
                for j, R in enumerate(fields):
                    if not table[i][j]:
                        continue
                    for y in R:
                        moved = permute(y, right) - root
                        for x in L:
                            add(x + moved, table[i][j])
    return D * den, linear, squares


def lookup(mask):
    return tuple(
        sum(((w // 3**i) % 3) * 3 ** (i + j) for i in range(5) if i + j in mask)
        for j in (0, 5, 10)
        for w in range(243)
    )


def statuses(v, s):
    common = True
    for i in range(s):
        e = v % 3
        v //= 3
        if e == 2:
            return 0
        if not e:
            common = False
    return 2 if common else 1


def tables(linear, squares):
    # For the local squares the first four or five positions contain
    # the two disjoint extra lists. The remaining digits are inputs.
    bymask = defaultdict(dict)
    for (m, w), d in linear.items():
        bymask[m][w] = d
    pre = [(lookup(m), t) for m, t in bymask.items()]
    pure = [(lookup(m), t) for m, t in squares.items()]
    check(all(max(m, default=-1) < 10 for m in bymask))
    lookup3 = [[statuses(v, k) for k in range(6)] for v in range(243)]
    P = {}
    for f in bases(5):
        low = f % 243
        mid = f // 243
        word4 = f // 729
        q = defaultdict(int)
        for F, t in pre:
            row = t.get(F[low] + F[243 + mid])
            if row:
                for k, v in row.items():
                    q[k] += v
        fixed = q["a"]
        for i in range(1, 5):
            if lookup3[word4][i] == 1:
                fixed += q["T", i]
        z = []
        for last in range(243):
            val = fixed + (q["d"] if last % 3 == 1 else 0)
            for i, s in enumerate(lookup3[last][1:], 1):
                if s == 1:
                    val += q["R", i]
                if s == 2:
                    val += q["U", i]
                if i <= 4 and s == 2 and lookup3[word4][i] == 2 and last < 81:
                    val += q["M", i]
            z.append(val)
        P[f] = z
    return P, pure


def verify(data, expected=None, log=True):
    den, linear, squares = prepare(data)
    P, pure = tables(linear, squares)
    best = None
    cnt = 0
    for orbit in representatives():
        total = 0
        for w in orbit:
            f, u = divmod(w, 59049)
            val = P[u][f]
            x = u % 243
            y = u // 243
            for lut, table in pure:
                val += table.get(lut[x] + lut[243 + y] + lut[486 + f], 0)
            total += val
        check(total < 0, "a nonnegative orbit")
        v = Q(total, len(orbit) * den)
        if best is None or v > best:
            best = v
        cnt += 1
    if expected is not None:
        check(best == expected, "wrong maximum")
    if log:
        print("All", cnt, "orbits negative. Largest", best)
    return best


if __name__ == "__main__":
    p = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).with_name("degree.json")
    )
    verify(
        json.loads(p.read_text(encoding="utf-8")),
        expected=Q(-136732800417346003202224801, 7225344000000000000000000000000000000),
    )
