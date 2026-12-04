# Counterexample to the Midas Conjecture

**Status:** found by the exhaustive search on 2026-12-04, then re-checked by an independent
implementation (`search/verify_counterexample.py`) using exact arithmetic. **It is not yet verified
in Lean** (see "Lean status" below). The conjecture's statement has not been changed.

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

## Lean status

Not formalized yet. A Lean proof of `¬ MidasConjecture G` needs two parts.
* `f` is an irreducible expanding train track homotopy equivalence. The homotopy equivalence is
  the hard step: the vertex map of `f` is not a bijection, so
  `GraphMap.isHomotopyEquiv_of_inverse` does not apply directly.
* Every map with entry sum ≤ 10 has stretch `> λ_f`. This finite range is the kind
  `FiniteRange.lean` already handles (`certR` with a ratio `P/Q` strictly between `λ_f` and the
  tribonacci constant).
