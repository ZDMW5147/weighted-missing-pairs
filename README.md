# Weighted missing pairs and directed triangles

[Read the preprint](paper.pdf) · [Inspect the four statements on Boolean matrices](Statements.lean) · [Typst source](paper.typ)

This repository gives two bounds for finite oriented graphs with no directed triangle. Opposite arcs and loops are excluded. The triangle case of the Caccetta–Häggkvist conjecture asks for the degree threshold $n/3$ in all orders. That problem remains open in this work.

## The results

Give each vertex $i$ a nonnegative real weight $x_i$. Write $X$ for the total weight and $d$ for the minimum weight of an out-neighborhood.

* **Missing pairs.** Summing $x_i x_j$ over unordered pairs of distinct, nonadjacent vertices gives at least $5d^2/4$. In particular the ordinary count is at least $5d^2/4$ for unit weights and minimum outdegree $d$.
* **Degree.** If the support has at least two elements, some vertex $i$ of positive weight has outgoing weight strictly below $(3377/10000)(X-x_i)$. The supremum of minimum outdegree divided by order is strictly below $3377/10000$.
* **Finite orders.** Minimum outdegree at least $n/3$ forces a directed triangle for $2\le n\le 77$, for $n\equiv1\pmod 3$ through 229 and for $n\equiv2\pmod 3$ through 152. These ranges follow by rounding the degree inequality.

The proof of the first bound keeps two vertex measures at a minimum of a quadratic form. The second measure gives multipliers of the tight constraints. We sample the two measures together to get a finite set of inequalities. Applying the result to common out-neighborhoods strengthens a separate six-position calculation. Sections 5–7 and 8–10 of the paper give the two arguments.

## Inspect or rebuild the Lean proofs

The standalone statements in [Statements.lean](Statements.lean) are the shortest entry point. The theorem `DirectMissing.direct` sums **ordered** distinct pairs, so the coefficient in that statement is doubled. The other statements are `DirectDegree.weighted`, `DirectDegree.forcing` and `DirectDegree.finite_orders`.

The largest Lean source is distributed as [SixGrid.lean.xz](SixGrid.lean.xz). Before building, run [restore_grid.py](restore_grid.py) once using Python 3 with the standard library. It decompresses the file without generating any proof data. It verifies the original 13,173,864 bytes against SHA-256 `1764dff55dfce52fc68b7e9675b4e97074ef23a977be614acaec1a35ae494fec` and leaves local edits in place. Alternatively, run `xz -dk SixGrid.lean.xz` and verify this digest.

The files `lean-toolchain` and `lakefile.toml` select Lean 4.37.1 and a fixed mathlib revision. Run these commands from the repository directory with the Lean toolchain manager available. Fetching the mathlib cache is optional.

```text
python -I restore_grid.py
lake update
lake exe cache get
lake build FiveHalves SixTheory SixSlack SixPatterns
lake build SixGrid
lake build Signs0 Signs1
lake build Signs2 Signs3
lake build Signs4 Signs5
lake build Signs6 Signs7
lake build
```

The intermediate builds limit the number of simultaneous large jobs. On a low-memory system build one sign module per command. Allow several hours for the full check. A single `lake build` also requests all the modules. The files use kernel reduction for their finite checks and contain axiom reports. The Lean build reads the proof data in the Lean sources directly. It does not run Python, import an optimization package or rely on an oracle for the signs.

| Module | What it proves |
| --- | --- |
| [FiveHalves](FiveHalves.lean) | The auxiliary bound $7/20$, the multiplier construction, the mixed inequalities and the removal of self-pairs |
| [SixTheory](SixTheory.lean) | The degree reduction, integration of the inequalities, relabeling and the arithmetic used by the checker |
| [SixSlack](SixSlack.lean) | Uniform strictness by perturbing a real parameter |
| [SixPatterns](SixPatterns.lean) | Coverage by the 6583 representatives using decreasing ranks |
| [SixGrid](SixGrid.lean.xz) | Agreement between the integer tables and the formula for the score |
| [Signs0](Signs0.lean) through [Signs7](Signs7.lean) | One proof by `decide +kernel` per sign |
| [SixBound](SixBound.lean) | The degree theorem for finite types |
| [Statements](Statements.lean) | Consequences for explicit finite matrices |

## Check the arithmetic separately

With Python 3.10 or newer the following checks need only the standard library. These programs reconstruct the finite tests from the JSON data using their own graph enumeration. They cover the finite calculations. The mathematical reductions and all four endpoint statements are in Lean.

```text
python -I verify_weights.py
python -I verify_degree.py
```

The mixed calculation has 426 typed orbits at order four and 8992 at order five. Their largest sums are $-3$ and $0$. The six-position calculation requires strict negativity in all 6583 orbits. Its largest average is

$$
-\frac{136732800417346003202224801}{7225344000000000000000000000000000000}.
$$

## Sources and status

The six-position calculation builds on [Nakamoto Umaru](https://github.com/hhmm-umr/caccetta-haggkvist-triangle-bounds/tree/b6c3ac94aafaadfe1aec2898c916d9cb6597b32f) and [Peiwei Wu and Qian Peng](https://github.com/zxcipo753/caccetta-haggkvist-farkas-bound-033793/tree/a5dce16ae724712e7fb01d1358c1cdc8ddffc559). The latter work supplies the multiplier starting point and the initial numerical table. The second calculation uses a new local bound, a new target and new numerical coefficients. The paper describes the search in Section 12. See [NOTICE](NOTICE) and [LICENSE](LICENSE) for the provenance of the adapted data.

The manuscript, searches, verification programs and formal proofs were prepared with OpenAI Codex. This is a preprint without peer review. The formal proofs concern the stated mathematical assertions. Priority, the literature comparison and the search heuristics require separate assessment.
