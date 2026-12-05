# A second counterexample to the Midas Conjecture

**Status:** found on 2026-12-05 by the matrix-enumeration search (`search/decide2.py`, which
runs `search/fastenum.c` and then `search/matenum3.c`). Re-checked by an independent
implementation (`search/verify_counterexample_2.py`, exact arithmetic; output in
`results/verify_counterexample_2.out`, which ends with `VERIFIED`). **Proved in Lean**: `TrainTrack.Counterexample2.not_midas : ¬ MidasConjecture cex` in
`Counterexample2.lean` (axioms `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`).
The conjecture's statement was not changed.

> **Midas Conjecture** (`MidasConjecture.lean`). Among the irreducible expanding train track maps
> (homotopy equivalences) of a graph `G`, some map has both the smallest transition-matrix entry
> sum and the smallest stretch factor.

The graph is not isomorphic to the first counterexample `r3v4_00_01_12_13_23_23`
(`results/COUNTEREXAMPLES.md`). That graph has a loop and a separating edge. This one has
**neither**: it is a cubic, 2-edge-connected graph. So a bridge is not what makes the conjecture
fail.

## The graph `r3v4_01_01_02_13_23_23`

Rank 3. It has 4 vertices and 6 edges, and every vertex has valence 3:

    e0 : v0 → v1
    e1 : v0 → v1   (e0, e1 form a bigon)
    e2 : v0 → v2
    e3 : v1 → v3
    e4 : v2 → v3
    e5 : v2 → v3   (e4, e5 form a bigon)

That is, the 4-cycle `v0 v1 v3 v2` with two opposite edges doubled: two bigons joined by the two
edges `e2` and `e3`. There are no loops and no separating edges. (In the search's naming,
`r3v4_…` lists the edges `0-1 0-1 0-2 1-3 2-3 2-3`.) This is the one rank-3 graph that the first
search did not check, because it stopped at the first counterexample.

Notation: `ēi` is `ei` reversed. In the search's letter encoding, `2e` is `e` forward and
`2e+1` is `e` backward.

## The map `f`: entry sum 10, stretch `≈ 1.46557`

Vertex map `v0 ↦ v2, v1 ↦ v0, v2 ↦ v3, v3 ↦ v1`. Edge map:

    e0 ↦ ē2
    e1 ↦ e4 ē3 ē0
    e2 ↦ e5
    e3 ↦ e0
    e4 ↦ ē3
    e5 ↦ ē3 ē0 e1

(Letter encoding: `phi = (2, 0, 3, 1)`, `((5,), (8, 7, 1), (10,), (0,), (7,), (7, 1, 2))`.)

* **Graph map.** Every image is a nonempty reduced edge path between the images of the
  endpoints. For example, `e1 : v0 → v1` maps to `e4 ē3 ē0 : v2 → v3 → v1 → v0`.
* **Homotopy equivalence.** Take the spanning tree `{e0, e2, e3}` rooted at `v0`. The free basis
  of `π₁(G, v0)` is `x1, x2, x3`: the loops through `e1`, `e4`, `e5`. Change basepoint along the
  tree path `e2` from `v0` to `f(v0) = v2`. The induced map is

      x1 ↦ x2,   x2 ↦ x3,   x3 ↦ x3 x1

  This is an automorphism of `F₃`. Nielsen reduction reaches `{x1, x2, x3}`. Explicitly, the
  inverse is `x1 ↦ x2⁻¹ x3, x2 ↦ x1, x3 ↦ x2`, and both composites were checked to be the
  identity.
* **Train track.** The turns taken by the images are closed under `Df` and contain no
  degenerate turn. Separately, `f^k(e)` was checked to be reduced for every edge `e` and every
  `k ≤ 8`.
* **Irreducible.** Transition matrix (row `i` counts the edges crossed by `f(eᵢ)`):

      e0: 0 0 1 0 0 0
      e1: 1 0 0 1 1 0
      e2: 0 0 0 0 0 1
      e3: 1 0 0 0 0 0
      e4: 0 0 0 1 0 0
      e5: 1 1 0 1 0 0

  `(I + M)⁵ > 0`. Entry sum **10**.
* **Stretch factor.** The characteristic polynomial is `(x + 1)(x² + 1)(x³ − x² − 1)`. Its Perron
  root is the supergolden ratio (Narayana's constant) `λ_f ≈ 1.4655712319`, the real root of
  `x³ − x² − 1`.

## The minimal entry sum is 9, and every map with entry sum 9 stretches by the golden ratio

A map with entry sum 9 (`f_min`) has vertex map `v0 ↦ v1, v1 ↦ v2, v2 ↦ v0, v3 ↦ v1` and edge
map

    e0 ↦ ē1 e2,  e1 ↦ e3 ē4,  e2 ↦ ē0,  e3 ↦ e5 ē3,  e4 ↦ e0,  e5 ↦ e1

(letter encoding `((3, 4), (6, 9), (1,), (10, 7), (0,), (2,))`). It is an irreducible expanding
train track homotopy equivalence. Its characteristic polynomial is
`x (x − 1)(x² − x − 1)(x² + x + 1)`, so its stretch is the golden ratio `≈ 1.6180339887`.

No valid map has entry sum `≤ 8`. There are 32 valid maps with entry sum 9, and all of them
have stretch exactly the golden ratio.

`verify_counterexample_2.py` checks the part of this that the counterexample needs, with no code
shared with the search. It enumerates all `26 532` edge assignments with entry sum ≤ 9, over all
vertex maps:

* only 576 of them have an irreducible transition matrix;
* 48 of those have Perron root ≤ `λ_f` (+10⁻⁶);
* none of the 48 is a train track.

So **no irreducible expanding train track map with entry sum ≤ 9 has stretch ≤ `λ_f`.**

## Why this refutes the conjecture

Suppose some map `f₀` had both the minimal entry sum and the minimal stretch.
* Its entry sum would be the minimal one, which is at most 9, because `f_min` exists.
* So its stretch factor would be greater than `λ_f ≈ 1.46557`.
* But `f` has stretch `λ_f`, so `f₀`'s stretch would not be minimal.

So no such `f₀` exists, and **`MidasConjecture` fails for this graph.** The same argument refutes
`MidasConjectureMatrix`.

## The full picture on this graph (matrix method)

`matenum3` enumerates every irreducible nonnegative integer matrix `M` that satisfies two
conditions:
* it is compatible with some vertex map: row `i` is supported on a connected edge set joining
  the images of `eᵢ`'s endpoints, with the right degree parity;
* `ρ(M) ≤ CAP`.

It needs no entry-sum bound. It then realizes the rows as reduced paths with exactly those edge
counts and tests train track (C) and homotopy equivalence (Python). With `CAP` = golden ratio,
it finds every valid map with stretch ≤ golden:

| entry sum | stretch | valid maps |
|---|---|---|
| 9  | golden ratio `1.6180339887` (`x² − x − 1`) | 32 |
| 10 | supergolden `1.4655712319` (`x³ − x² − 1`) | 16 |
| 10 | golden ratio | 176 |
| 11 | golden ratio | 128 |
| 12 | golden ratio | 64 |

With `CAP = λ_f`, nothing lies below `λ_f`. So the **global minimum stretch is the supergolden
ratio**. It is attained only by the 16 maps with entry sum 10 (16 different transition
matrices; the 16 maps form a single orbit under conjugation `f ↦ σ f σ⁻¹` by the graph's 16
automorphisms, so up to symmetry `f` is the unique map of minimal stretch). At the minimal entry sum, 9, the
stretch is the golden ratio. The two minima are attained at different entry sums, 9 and 10.

For comparison, the old method would need the Ham–Song bound. Here `λ_9` is the golden ratio and
`n = 6`, so every entry sum up to `S* = 22` would have to be enumerated. The matrix method
decides the graph in about a minute on 4 cores.

## How it was checked

1. `search/decide2.py "4; 0-1 0-1 0-2 1-3 2-3 2-3"`:
   * `fastenum` finds `m = 9`, with 32 valid maps, all of stretch golden.
   * `matenum3` with `CAP` = golden finds 416 valid maps with stretch ≤ golden (table above),
     including all 32 maps at `m`. That is a built-in consistency check.
   * Exact sympy comparison then finds the 16 maps of stretch `λ_f < φ`.
   * Log: `results/search_log_2.csv`. Raw maps: `results/COUNTEREXAMPLE_2_RAW.txt`.
2. Cross-check of the matrix method against the path enumerator: `search/crosscheck_mat.py`
   compared, for every entry sum `s ≤ 15`, the sets of valid maps with stretch ≤ golden found by
   `matenum3` and by `fastenum`. They are identical on this graph (32, 192, 128, 64 maps at
   `s = 9…12`, none for `s = 13…15`). They are also identical on the first counterexample graph,
   at cap = tribonacci.
3. `search/verify_counterexample_2.py` is the verifier of the first counterexample with only the
   data block changed. It imports nothing from the search code:
   * its own path enumeration;
   * train track checked two ways (turn closure, and brute-force iterates);
   * irreducibility by matrix powers;
   * homotopy equivalence by Nielsen reduction of the induced map on `π₁`, where the search used
     Stallings folding;
   * exact Perron roots (sympy real roots).

   Output: `results/verify_counterexample_2.out` ends with `VERIFIED`.

## Lean status: proved

`Counterexample2.lean` was generated by `search/gen_counterexample_2.py`, an adaptation of
`gen_counterexample.py`, and checked by `lake build` in about 90 s. It proves the following:

* `fMap_irreducibleTrainTrack`: `f` is an irreducible expanding train track homotopy
  equivalence.
  * Homotopy inverse via `isHomotopyEquiv_of_homotopy`.
  * Primitivity via `M⁹ > 0`.
  * Expanding via `certR 6 14 10`.
* `fMap_stretch_lt`: its stretch is `< 1.4661`, by a Collatz–Wielandt vector.
* `fminMap_irreducibleTrainTrack`, `fminMap_entrySum`: a valid map with entry sum 9. Here
  primitivity is via `M⁶ > 0`.
* `stretch_ge_of_le_nine`: every irreducible expanding train track map with entry sum `≤ 9` has
  stretch `≥ 1.6`. This is a kernel-checked enumeration of all edge assignments in 256 blocks.
  Each assignment is reducible (`notIrrB`), not a train track (`notTTB`), or certified by
  `certR 9 16 10`.
* `not_midas : ¬ MidasConjecture cex` and `not_midasMatrix : ¬ MidasConjectureMatrix cex`.
