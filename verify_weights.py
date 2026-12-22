"""Independent exact check of the two finite inequalities in the paper.

Run with Python 3.10 or later. Only the standard library is used.
Ternary digits are signed, with 1 for an arc to the later position.
Both tables include the factor 20. All operations on scores are integral.
"""

from itertools import permutations, product
from pathlib import Path
import json


def require(test, msg="malformed certificate"):
    if not test:
        raise ValueError(msg)


def endpoints(n):
    return [(i, j) for j in range(n) for i in range(j)]


def arc(g, i, j):
    if i < j:
        return g[j * (j - 1) // 2 + i]
    if i > j:
        return -g[i * (i - 1) // 2 + j]
    return 0


def valid(g, n):
    for k in range(n):
        for j in range(k):
            for i in range(j):
                if arc(g, i, j) == arc(g, j, k) == arc(g, k, i) != 0:
                    return False
    return True


def relabel(g, p):
    return tuple(arc(g, p[i], p[j]) for i, j in endpoints(len(p)))


def graphs(n):
    """Return all admissible uncoloured orbits, with all relabellings."""
    order = list(permutations(range(n)))
    seen = set()
    for g in product((-1, 0, 1), repeat=n * (n - 1) // 2):
        if g in seen or not valid(g, n):
            continue
        labels = [relabel(g, p) for p in order]
        seen.update(labels)
        yield g, order, labels
    require(len(seen) == {4: 549, 5: 30535}[n], "graph count")


def cone(v):
    if -1 in v:
        return 0
    return 7 if all(v) else 20


def integers(v, n):
    require(len(v) == n and all(type(x) is int for x in v))


def ambient(z):
    D = z["prior"]
    L = z["squares"]
    require(len(D) == 27 and len(L) == 8)
    for row in D:
        integers(row, 2)
        require(min(row) >= 0)
    for row in L:
        integers(row, 9)
    order = (0, 1, -1)
    coeff = dict(zip(product(order, repeat=3), D))
    column = dict(zip(product(order, repeat=2), zip(*L)))

    def score(g):
        a, b, d, e, f, _ = g
        u, v = coeff[a, b, d]
        t = u * (20 * (e == 1) - 7)
        if a == 1:
            t += v * (cone((e, f)) - 7)
        if a == -1:
            t += 20 * sum(x * y for x, y in zip(column[b, d], column[e, f]))
        return t

    scores = [sum(map(score, labels)) for _, _, labels in graphs(4)]
    require(len(scores) == 32 and max(scores) <= -24, "ambient inequality")
    print("Ambient degree bound   32 orbits, largest sum", max(scores))


def tables(z):
    const = {}
    fresh = {}
    nonzero = 0
    for c, g, h, l, b, r, a in z["roots"]:
        integers(c, 4)
        integers(g, 6)
        for v in (l, b, r):
            integers(v, 4)
        integers(a, 15)
        c = tuple(c)
        g = tuple(g)
        require(all(x in (0, 1) for x in c) and all(abs(x) <= 1 for x in g))
        require(type(h) is int and min(h, *r, *a) >= 0 and valid(g, 4))
        require(
            all(c[i] or x >= 0 for i, x in enumerate(l)), "negative load multiplier"
        )
        nonzero += sum(x != 0 for x in (h, *l, *b, *r, *a))
        require((c, g) not in const)
        rules = []
        for mask, w in enumerate(a, 1):
            if not w:
                continue
            J = [i for i in range(4) if mask >> i & 1]
            require(
                any(all(i == j or arc(g, i, j) == 1 for i in J) for j in J),
                "missing sink",
            )
            rules.append((w, J))
        const[c, g] = 50 * h - 20 * sum(l) - 13 * sum(r) - 20 * sum(a)
        for v in product((-1, 0, 1), repeat=4):
            X = sum(20 * (l[i] * (e == 1) - b[i] * (e == 0)) for i, e in enumerate(v))
            X += sum(w * cone([v[i] for i in J]) for w, J in rules)
            P = -20 * h + sum(
                20 * b[i] * (e == -1) + r[i] * cone((-e,)) for i, e in enumerate(v)
            )
            fresh[c, g, 0, v] = X
            fresh[c, g, 1, v] = P
    require(len(const) == 426)
    print("Nonzero multipliers  ", nonzero)
    return const, fresh


def check_scores(z):
    const, fresh = tables(z)
    for n in (4, 5):
        scores = []
        labelled = 0
        for g, order, labels in graphs(n):
            autos = [p for p, f in zip(order, labels) if f == g]
            for c in product((0, 1), repeat=n):
                orbit = [tuple(c[i] for i in p) for p in autos]
                if min(orbit) != c:
                    continue
                labelled += len(order) // orbit.count(c)
                s = 0
                for p, f in zip(order, labels):
                    u = tuple(c[i] for i in p[:4])
                    if n == 4:
                        s += const.get((u, f), 0)
                    else:
                        s += fresh.get((u, f[:6], c[p[4]], f[6:]), 0)
                scores.append(s)
        require(
            (len(scores), labelled) == {4: (426, 8784), 5: (8992, 977120)}[n],
            "typed graph count",
        )
        require(
            max(scores) < 0 if n == 4 else max(scores) <= 0, "two-weight inequality"
        )
        print(
            f"Order {n}              {len(scores)} orbits, {labelled} labelled, largest sum {max(scores)}, zero sums {scores.count(0)}"
        )


def verify(z):
    ambient(z)
    check_scores(z)


if __name__ == "__main__":
    verify(json.loads(Path(__file__).with_name("weights.json").read_bytes()))
