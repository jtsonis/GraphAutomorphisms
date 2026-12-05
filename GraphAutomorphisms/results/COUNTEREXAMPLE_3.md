# A third counterexample to the Midas Conjecture (rank 4)

**Status:** found on 2026-12-05 by the rank-4 scan (`search/run_rank4_decide2.py` → `decide2.py`:
`fastenum` for the minimal entry sum, then the complete matrix enumeration `matenum3` at
`CAP = λ_m`). Re-checked by an independent implementation, `search/verify_counterexample_3.py`,
with exact arithmetic. Its output, `results/verify_counterexample_3.out`, ends with `VERIFIED`.
**Not formalized in Lean.** The conjecture's statement was not changed.

## The graph `r4v3_00_00_01_11_12_22`

Rank 4, with 3 vertices and 6 edges:

    e0 : v0 → v0   (loop)
    e1 : v0 → v0   (loop)
    e2 : v0 → v1   (bridge)
    e3 : v1 → v1   (loop)
    e4 : v1 → v2   (bridge)
    e5 : v2 → v2   (loop)

That is, a chain of three vertices joined by two bridges: two loops at `v0` and one loop each at
`v1` and `v2`. The valences are 5, 4 and 3. This was only the third rank-4 graph the scan
decided; it orders graphs by edge count.

Notation: `ēi` is `ei` reversed. Letter encoding: `2e` is `e` forward, `2e+1` is `e` backward.

## A map `f`: entry sum 13, stretch `2cos(π/7) ≈ 1.8019377`

Vertex map `v0 ↦ v1, v1 ↦ v0, v2 ↦ v0`. Edge map:

    e0 ↦ e3
    e1 ↦ e4 e5 ē4
    e2 ↦ ē2 e0
    e3 ↦ e1
    e4 ↦ ē0
    e5 ↦ e1 ē0 e2 e3 ē2

(Encoding: `((6,), (8, 10, 9), (5, 0), (2,), (1,), (2, 1, 4, 6, 5))`.)

* **Valid graph map**, irreducible (`(I+M)⁵ > 0`).
* **Train track:** checked by turn closure, and by `f^k(e)` reduced for `k ≤ 10`.
* **Homotopy equivalence:** checked both by Nielsen reduction and by Stallings folding. On
  `π₁(G, v0)`, with the free basis `x1 = e0`, `x2 = e1`, `x3, x4` the loops through `e3, e5`
  (via the tree `{e2, e4}`), the induced images are `x3, x4, x1 x2 x1⁻¹, x2 x1⁻¹ x3`.
* **Characteristic polynomial** `x (x² + 1)(x³ − x² − 2x + 1)`: Perron root `2cos(π/7)`.

A second witness with entry sum 15 is in the verifier's data block,
`((11,), (11, 9, 7, 8), (9, 5), (4, 8, 11, 9, 5, 0), (0,), (2,))` with `φ = (2, 0, 0)`. It has the
same stretch.

## The minimal entry sum is 10, with stretch at least the tribonacci constant

* No valid map has entry sum `≤ 9`. There are 128 valid maps with entry sum 10, and the smallest
  stretch among them is the tribonacci constant `≈ 1.8392868`, the root of `x³ − x² − x − 1`.
* An example, `f_min`: `φ = (1, 2, 0)`, `((6,), (5, 0, 4), (8, 10), (10,), (9, 5), (2,))`, i.e.
  `e0 ↦ e3, e1 ↦ ē2 e0 e2, e2 ↦ e4 e5, e3 ↦ e5, e4 ↦ ē4 ē2, e5 ↦ e1`.
  Its characteristic polynomial is `(x − 1)(x² + x + 1)(x³ − x² − x − 1)`.
* **Independent exhaustive check** (`verify_counterexample_3.py`): it covers all 71 373 424 edge
  assignments with entry sum `≤ 10`, over all vertex maps.
  * 13 504 are irreducible, and 6 080 of those have Perron root `≤ λ_f` (plus a `1e-6` margin).
  * 1 344 of those are train tracks, and **none is a homotopy equivalence**.
  * The simple Nielsen procedure got stuck on 448 cases. An independently written Stallings
    folding decided all of them: none is a homotopy equivalence.
  * So every valid map with entry sum `≤ 10` stretches by more than `2cos(π/7)`.

Hence a map with the minimal entry sum (`10`) stretches by `≥ 1.839`, while `f` stretches by
`1.802`: **the Midas Conjecture fails for this graph.**

## The minimal stretch on this graph

The complete matrix enumeration at `CAP = λ_m` (tribonacci) found valid maps of stretch below
`λ_m` only at stretch exactly `2cos(π/7)`. There are 1 536 maps at entry sum 13 and 768 at entry
sum 15; the graph's loops give it many symmetries. So the minimal stretch is `2cos(π/7)`, attained
only at entry sums 13 and 15. This minimality is computational, with floating-point pruning
(margin `1e-6`), like the corresponding claims for the other two graphs.

## Remarks

* These are the same two numbers as in the first counterexample (`r3v4_00_01_12_13_23_23`):
  minimal entry sum with tribonacci stretch, beaten by `2cos(π/7)`. In both graphs, loops are
  attached to the rest by bridges.
* The scan stopped here, as the counterexample protocol says. 99 rank-4 graphs remain undecided
  (`results/rank4_decide2.out`).
