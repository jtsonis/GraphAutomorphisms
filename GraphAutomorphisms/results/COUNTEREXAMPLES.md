# Counterexample to the Midas Conjecture

**Status:** found by the exhaustive search on 2026-12-04, re-checked by an independent
implementation (`search/verify_counterexample.py`, exact arithmetic), and **proved in Lean**:
`TrainTrack.Counterexample.not_midas : ¬ MidasConjecture cex` in `Counterexample.lean` (axioms:
`propext`, `Classical.choice`, `Quot.sound` only; no `sorry`). The conjecture's statement was not
changed.

Later, the complete picture on this graph was determined (see the section on minimal stretch and
minimal entry sum below). The minimal stretch is the golden ratio, attained at entry sums 12 and 13.
The minimal entry sum is 10, where every map stretches by the tribonacci constant.

> **Midas Conjecture** (`MidasConjecture.lean`). Among the irreducible expanding train track maps
> (homotopy equivalences) of a graph `G`, some map has both the smallest transition-matrix entry
> sum and the smallest stretch factor.

## The graph `r3v4_00_01_12_13_23_23`

Rank 3. It has 4 vertices and 6 edges, and every vertex has valence 3:

    e0 : v0 → v0   (loop)
    e1 : v0 → v1
    e2 : v1 → v2
    e3 : v1 → v3
    e4 : v2 → v3
    e5 : v2 → v3   (e4, e5 form a bigon)

That is, a loop at `v0`, joined by the edge `e1` to a theta graph (`v1`, `v2`, `v3`: edges
`e2`, `e3`, and the double edge `e4`, `e5`). (In the search's naming, `r3v4_…` lists the edges
`0-0 0-1 1-2 1-3 2-3 2-3`.)

Notation: `ēi` is `ei` reversed.

## The map with entry sum 11 and stretch `2cos(π/7) ≈ 1.80194`

Vertex map `v0 ↦ v2, v1 ↦ v1, v2 ↦ v1, v3 ↦ v2`. Edge map:

    e0 ↦ e4 ē5
    e1 ↦ ē2
    e2 ↦ ē1 e0 e1
    e3 ↦ e3 ē4
    e4 ↦ e2
    e5 ↦ e3 ē4

(In the search's letter encoding, `2e` is forward and `2e+1` backward:
`((8, 11), (5,), (3, 0, 2), (6, 9), (4,), (6, 9))`.)

* It is a graph map: every image is a reduced edge path between the images of the endpoints.
* **Homotopy equivalence.** Take the spanning tree `{e1, e2, e3}` rooted at `v0`. The free basis
  of `π₁(G, v0)` is `x1 = e0`, `x2` = the loop through `e4`, `x3` = the loop through `e5`. Changing basepoint along
  the tree path from `v0` to `f(v0) = v2`, the induced map is

      x1 ↦ x2 x3⁻¹,   x2 ↦ x1 x2,   x3 ↦ x1

  This is an automorphism of `F₃`. Nielsen reduction reaches `{x1, x2, x3}`; explicitly, the
  inverse is `x1 ↦ x3, x2 ↦ x3⁻¹ x2, x3 ↦ x1⁻¹ x3⁻¹ x2` (both composites were checked to be the identity).
* **Train track.** The turns taken by the images are closed under `Df` and contain no
  degenerate turn. Separately, `f^k(e)` was checked to be reduced for every edge `e` and every
  `k ≤ 8`.
* **Irreducible.** Transition matrix (row `i` counts the edges crossed by `f(eᵢ)`):

      e0: 0 0 0 0 1 1
      e1: 0 0 1 0 0 0
      e2: 1 2 0 0 0 0
      e3: 0 0 0 1 1 0
      e4: 0 0 1 0 0 0
      e5: 0 0 0 1 1 0

  `(I + M)⁵ > 0`. Entry sum **11**.
* **Stretch factor.** The characteristic polynomial is `x³ (x³ − x² − 2x + 1)`. Its Perron root is
  `λ_f = 2cos(π/7) ≈ 1.8019377358`.

## Every map with entry sum ≤ 10 stretches by more than `λ_f`

The minimal entry sum on this graph is **10** (search: 16 maps). The smallest stretch factor among
the irreducible expanding train track homotopy equivalences with entry sum 10 is the **tribonacci
constant** `≈ 1.8392867552`, the root of `x³ − x² − x − 1`. One example (`f_min`) has vertex map
`v0 ↦ v2, v1 ↦ v1, v2 ↦ v1, v3 ↦ v0` and edge map

    e0 ↦ e4 ē5,  e1 ↦ ē2,  e2 ↦ e3 ē4 ē2,  e3 ↦ ē1,  e4 ↦ ē1 e0,  e5 ↦ ē1

`verify_counterexample.py` enumerates all `127 204` edge assignments with entry sum ≤ 10, over all
vertex maps. Only 712 of them have an irreducible transition matrix. 480 of those have Perron
root ≤ `λ_f`, and none of the 480 is a train track. So **no irreducible expanding train track map
with entry sum ≤ 10 has stretch ≤ `λ_f`.**

## Why this refutes the conjecture

Suppose some map `f₀` had both the minimal entry sum and the minimal stretch.
* Its entry sum would be the minimal one, `10`.
* So its stretch factor would be at least the tribonacci constant, `≈ 1.83929`.
* But `f` has stretch `≈ 1.80194`, which is smaller.

So no such `f₀` exists, and **`MidasConjecture` fails for this graph.** The smallest stretch is
not attained at the smallest entry sum.

## The whole picture on this graph: minimal stretch and minimal entry sum

Later searches (2026-12-04/05) settled both extremes on this graph. They show that the map `f` above is not even
the best witness. Edges are named in the order `a, b, c, d, e, f` = `e0, …, e5` (`a` is the loop, `b` the bridge).
The transition matrix has rows `a…f`, where row `x` counts the edges crossed by the image of `x`. A vertex map is
written as the images of `v0 v1 v2 v3`.

### Minimal stretch factor: the golden ratio `(1+√5)/2 ≈ 1.618034`

**No valid map has stretch below the golden ratio, and exactly 32 maps (8 matrices) attain it.**
How this was established:

* `search/min_stretch_enum.c` (first stage) lists, for each of the 256 vertex maps, every
  nonnegative integer matrix that satisfies all of the following:
  * row `i` is supported on a connected edge set joining the images of `src(i)` and `tgt(i)`;
  * the matrix is strongly connected;
  * its Perron root is `≤ CAP`.

  The pruning is by Collatz–Wielandt lower bounds, which are monotone in the entries.
  **No entry-sum bound is used.** In a strongly connected matrix every entry lies on a cycle, so
  raising any entry eventually pushes the Perron root above `CAP`.
* `search/min_stretch_realize.py` (second stage) realizes each row as reduced edge paths with
  exactly those edge counts. It then tests train track, homotopy equivalence and irreducibility.
* `CAP = 1.6`: 152 830 candidate matrices, 16 realizable by paths, **0 valid maps**
  (`results/min_stretch_below_1p6.out`).
* `CAP = (1+√5)/2`: 294 662 candidate matrices, 32 realizable, **32 valid maps, all with stretch
  exactly `(1+√5)/2`** (`results/min_stretch_golden.out`).
* **Cross-check:** a separate scan by exact entry sum with `fastenum` (`search/scan_stretch_cap.py`,
  cap `2cos(π/7)`, entry sums 11–20, `results/scan_cap_2cos_pi7.out`) finds exactly the same 32
  golden-ratio maps, at entry sums 12 and 13. Its maps of stretch `2cos(π/7)` all have entry
  sums 11–13. Up to entry sum 20 it finds nothing else at or below `2cos(π/7)`.
* `search/verify_min_stretch.py` re-checks all 32 maps with the independent code of
  `verify_counterexample.py`:
  * own path code;
  * train track two ways;
  * homotopy equivalence by Nielsen reduction;
  * exact sympy roots.

  Output: `results/verify_min_stretch.out`, `VERIFIED`.
* **Caveat:** the pruning uses floating point, with a margin of `1e-6`. It is not kernel-checked,
  unlike `not_midas`.

The 8 matrices, each realized by 4 maps. The 4 maps differ only in the orientation of the loop
`a` in the images of `a` and of `d` (or `c`).

| `|M|` | matrix rows `a…f` | one map |
|---|---|---|
| 12 | 120000 001000 000010 121000 001001 000100 | v↦1231: a↦b̄ab, b↦c, c↦e, d↦c̄b̄ab, e↦f̄c̄, f↦d̄ |
| 12 | 120000 001000 000001 121000 000100 001010 | v↦1231: a↦b̄ab, b↦c, c↦f, d↦c̄b̄ab, e↦d̄, f↦ēc̄ |
| 12 | 120000 000100 120100 000010 000101 001000 | v↦1312: a↦b̄ab, b↦d, c↦d̄b̄ab, d↦ē, e↦df̄, f↦c |
| 12 | 120000 000100 120100 000001 001000 000110 | v↦1312: a↦b̄ab, b↦d, c↦d̄b̄ab, d↦f̄, e↦c, f↦dē |
| 13 | 120000 001000 000010 122000 000001 001100 | v↦1232: a↦b̄ab, b↦c, c↦e, d↦c̄b̄abc, e↦f̄, f↦d̄c |
| 13 | 120000 001000 000001 122000 001100 000010 | v↦1232: a↦b̄ab, b↦c, c↦f, d↦c̄b̄abc, e↦d̄c, f↦ē |
| 13 | 120000 000100 120200 000010 000001 001100 | v↦1332: a↦b̄ab, b↦d, c↦d̄b̄abd, d↦ē, e↦f̄, f↦d̄c |
| 13 | 120000 000100 120200 000001 001100 000010 | v↦1332: a↦b̄ab, b↦d, c↦d̄b̄abd, d↦f̄, e↦d̄c, f↦ē |

Characteristic polynomials: `x(x+1)(x²−x−1)(x²−x+1)` for `|M| = 12`, and `x²(x²+1)(x²−x−1)` for
`|M| = 13`. Up to the graph's symmetries (swapping `e ↔ f`; swapping `v2 ↔ v3`, which swaps
`c ↔ d`), there is one matrix of each size.

**Remark.** Each of these maps sends the loop `a` to a conjugate of itself (`a ↦ b̄ a^{±1} b`).
So the induced outer automorphism fixes the conjugacy class of a primitive element, and it is
*reducible* as an element of `Out(F₃)`, even though the transition matrix is irreducible. The
conjecture as formalized asks only for an irreducible matrix, so these maps are admissible.

### Minimal entry sum: `|M| = 10`, attained by exactly 16 maps, all of stretch tribonacci `≈ 1.839287`

This comes from `fastenum` at entry sum 10 (`results/min_entry_sum_maps.out`); no valid map has
entry sum `≤ 9`. The 16 maps also pass `verify_min_stretch.py`. They come from 4 matrices, again
4 maps each:

| vertex map | matrix rows `a…f` | one map |
|---|---|---|
| 2110 | 000011 001000 001101 010000 010000 110000 | a↦ef̄, b↦c̄, c↦df̄c̄, d↦b̄, e↦b̄, f↦b̄a |
| 2110 | 000011 001000 001110 010000 110000 010000 | a↦ef̄, b↦c̄, c↦dēc̄, d↦b̄, e↦b̄a, f↦b̄ |
| 3101 | 000011 000100 010000 001101 010000 110000 | a↦ēf, b↦d̄, c↦b̄, d↦cfd̄, e↦b, f↦ab |
| 3101 | 000011 000100 010000 001110 110000 010000 | a↦ēf, b↦d̄, c↦b̄, d↦ced̄, e↦ab, f↦b |

So, on this graph:

| | entry sum | stretch |
|---|---|---|
| minimal entry sum | 10 | tribonacci ≈ 1.8393 (all 16 maps) |
| minimal stretch | 12 (and 13) | golden ratio ≈ 1.6180 |

The minimum stretch is attained only at entry sums 12 and 13, never at the minimum 10.

## How it was checked

1. `search/run_search.py` (C enumerator `fastenum.c`; each candidate re-checked in Python by
   `midas_search.py`, with exact sympy roots) reported it while scanning rank 3. That scan covers
   all 4-vertex rank-3 graphs up to their Ham–Song bounds. This graph's bound is `S* = 43`; the
   counterexample appeared at entry sum 11. The search then stopped.
2. `search/verify_counterexample.py` repeats the verification from scratch and imports nothing
   from the search code:
   * its own path enumeration;
   * train track checked two ways (turn closure, and brute-force iterates);
   * irreducibility by matrix powers;
   * homotopy equivalence by Nielsen reduction of the induced map on `π₁` (the search used
     Stallings folding);
   * exact Perron roots (sympy real roots, rational isolating intervals).

   Output: `results/verify_counterexample.out` ends with `VERIFIED`.

## Lean status: proved

`Counterexample.lean` (generated by `search/gen_counterexample.py`, checked by `lake build`):

* `fMap_irreducibleTrainTrack`: the entry-sum-11 map is an irreducible expanding train track
  homotopy equivalence. The homotopy equivalence comes from the new general criterion
  `GraphMap.isHomotopyEquiv_of_homotopy` (`HomotopyInverse.lean`): an explicit homotopy inverse,
  with vertex paths `v → g(f(v))` and the identities `g(f(e)) ≃ h(src e)⁻¹ · e · h(tgt e)`,
  `f(g(e)) ≃ k(src e)⁻¹ · e · k(tgt e)` checked by `decide`. Its vertex map is not a bijection.
* `fMap_stretch_lt`: its stretch factor is `< 1.8021` (Collatz–Wielandt upper bound
  `perronRoot_le_of_mulVec_le` with an explicit integer vector).
* `fminMap_irreducibleTrainTrack`, `fminMap_entrySum`: a valid map with entry sum 10.
* `stretch_ge_of_le_ten`: every irreducible expanding train track map with entry sum ≤ 10 has
  stretch `≥ 1.81`. This is a kernel-checked enumeration of all edge assignments
  (`FiniteRange.lean`), one `decide +kernel` per block. Each one is reducible (`notIrrB`), not a
  train track (`notTTB`), or certified `≥ 181/100` by an integer Collatz–Wielandt vector
  (`certR`).
* `not_midas : ¬ MidasConjecture cex` and `not_midasMatrix : ¬ MidasConjectureMatrix cex`.
* `GoldenMap.lean` (generated by `search/gen_golden.py`) proves the following:
  * `gMap_irreducibleTrainTrack`: the golden-ratio map `gMap` (first row of the table above,
    entry sum 12) is an irreducible expanding train track homotopy equivalence. Primitivity is
    shown via `M⁸ > 0`.
  * `gMap_stretch_lt`: its stretch is `< 1.61811`, by a Collatz–Wielandt vector.
  * `not_midas_golden : ¬ MidasConjecture cex`: a second refutation. The gap is about `0.19`
    (`≥ 1.81` versus `< 1.6182`) instead of `0.008`. The axioms are again only `propext`,
    `Classical.choice` and `Quot.sound`.
* The claim that the golden ratio is the *minimum* over all maps is computational only (see above).

## Context: what the search covered

Core graphs (connected, every vertex of valence ≥ 3) up to isomorphism, each checked
exhaustively up to its Ham–Song bound:

* **Rank 2 (complete):** the conjecture holds for the 2-rose and the 3-onion. The barbell has no
  irreducible expanding train track homotopy equivalence at all, so it holds there vacuously.
  This is a proof sketch plus a computation, in `results/SECOND_SEARCH_NOTES.md`.
* **Rank 3 (complete):** it holds for 13 of the 15 graphs (`K₄` is proved in Lean,
  `Tetrahedron.lean`). It **fails for two**:
  * `r3v4_00_01_12_13_23_23`: this file.
  * `r3v4_01_01_02_13_23_23`: found 2026-12-05, see **`results/COUNTEREXAMPLE_2.md`**. That
    graph is two bigons joined by two edges; it has no loop and no separating edge. Its minimal
    entry sum is 9, attained only by maps of golden-ratio stretch. Its minimal stretch is the
    supergolden ratio `≈ 1.46557` (root of `x³ − x² − 1`), attained only at entry sum 10.

* **Rank 4 (partial):** 12 graphs decided so far: 9 in the first search, 3 by `decide2.py`.
  The third one, **`r4v3_00_00_01_11_12_22`**, is a **third counterexample**, see
  **`results/COUNTEREXAMPLE_3.md`**. Its numbers are the same as here: minimal entry sum 10 with
  tribonacci stretch, beaten by `2cos(π/7)` at entry sum 13. It is verified independently with
  exact arithmetic but not yet formalized in Lean.

So two counterexamples have the smallest possible rank, 3. A separating edge is not necessary
for failure.
