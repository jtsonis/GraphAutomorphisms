# Midas Conjecture — progress log

Conjecture (`MidasConjecture.lean`): among irreducible expanding train track maps of a graph `G`,
some map has both the smallest transition-matrix entry sum and the smallest stretch factor.

Previously proved in Lean: the `n`-rose, the `n`-onion (`n ≥ 3`), the tetrahedron `K₄`.

---

## 2026-12-04 — Milestone 1: complete computational search, ranks 2–3 (rank 4 running)

### What was built

* `search/midas_search.py` — generalizes `search/k4search.py` (the original K₄ script) to any finite
  graph in the sense of `TrainTrack.Graph` (loops and multi-edges allowed). Same validity checks as
  the Lean definitions:
  * homotopy equivalence — induced map on π₁ is onto (Stallings folding; free groups are Hopfian),
    which is equivalent to the groupoid-bijection definition `GraphMap.IsHomotopyEquiv` on a
    connected graph;
  * train track — closure of the turns taken by edge images under `Df` has no degenerate turn
    (equivalent to `GraphMap.IsTrainTrack`: no iterate of an edge backtracks);
  * irreducible, expanding.
* `search/fastenum.c` — the same enumeration in C (~100× faster). It outputs candidates only; every
  candidate is re-checked in Python (irreducibility, train track, homotopy equivalence) and every
  stretch comparison that matters is done in exact arithmetic (sympy real roots of the
  characteristic polynomial).
* `search/crosscheck.py` — the pure-Python and C enumerators produce **identical** sets of valid maps
  on every rank-2 and rank-3 graph for entry sums `n+1 … n+4` (72/72 comparisons,
  `results/crosscheck.out`).
* `search/run_search.py` — the driver; logs every graph to `results/search_log.csv`.

### Key idea: the search is a *decision procedure*, not a sample

Let `m` be the minimal entry sum and `λ_m` the smallest stretch among maps of entry sum `m`. The
Ham–Song lemma (`Ham_Song`, already in Lean) gives `ρⁿ ≥ s − n + 1` for any irreducible `n×n` matrix
with entry sum `s`. So a map beating `λ_m` has `s < λ_mⁿ + n − 1`, and searching every map with
entry sum up to that bound **decides** the conjecture for the graph.

### Graphs searched

Connected multigraphs, every vertex of valence ≥ 3 (core graphs), up to isomorphism:
3 of rank 2, 15 of rank 3, 111 of rank 4.

### Results so far

See `results/search_log.csv` (one row per graph) and `results/run_r234.out` (full output).
All rank-2 and rank-3 graphs: **the conjecture holds** (exhaustive up to the Ham–Song bound), except the
rank-2 barbell (two loops joined by a bridge), which has no irreducible train track map with entry
sum ≤ 13 at all (so the conjecture is vacuous there if none exist; not proved).

Notable: the rank-3 graph `r3v3_01_01_02_02_12` (doubled edges 0–1 and 0–2, single edge 1–2) has
minimal stretch `≈ 1.16730`, the root of `x⁵ − x − 1`, smaller than the plastic number (the
minimum for the 3-rose and K₄). Its minimal entry sum is `n + 1 = 6`.

### What failed / bugs found

* The first Python enumerator built edge-coverage bitmasks with `sum` instead of bitwise OR, so a
  path crossing an edge in both directions corrupted the mask and some valid maps were pruned (it
  reported min entry sum 7 instead of 6 on one graph). Caught because the C version disagreed;
  fixed, and the cross-check above now passes. The original `k4search.py` did not have this
  pruning and is unaffected.
* The Mathlib build cache host was blocked by the cloud environment's network; a dedicated
  environment allowing `cache.mathlib.org` and `releases.lean-lang.org` fixed it.

### Next ideas (as of milestone 1)

* Lean: a *family* theorem for loopless graphs — entry sum `n+1` forces stretch ≥ μₙ (root of
  `xⁿ − x − 1`) because a reduced length-2 path cannot cross the same non-loop edge twice; entry sum
  ≥ `n+2` forces it by Ham–Song. Hence Midas holds for every loopless graph with a sum-`(n+1)` map
  of stretch μₙ (e.g. `r3v3_01_01_02_02_12`).

---

## 2026-12-04 — Milestone 2: loopless graphs (Lean), the doubled triangle (Lean)

### Proved in Lean (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only)

* `Loopless.lean`
  * `Loopless.rose_le_perronRoot_of_entrySum_succ` — an irreducible `ℕ`-matrix on `n ≥ 3` indices
    with entry sum `n + 1` and all entries `≤ 1` has Perron root `≥ μ_n` (root of `xⁿ − x − 1`).
    Proof: distance-to-the-branch-row potential `x_i = μ^(n−1−d(i))` is subinvariant
    (Collatz–Wielandt); the case where both successors of the branch row are at distance `n − 1`
    is impossible because `d` would then be a bijection onto `Fin n`.
  * `Loopless.rose_le_perronRoot_of_large` — entry sum `≥ n + 2` gives Perron root `≥ μ_n`
    (Ham–Song), on any index type.
  * `Loopless.loopless_rose_le_stretchFactor` — **on every loopless graph with `n ≥ 3` edges, every
    irreducible expanding train track map stretches by at least `μ_n`.** (Key point: on a loopless
    graph a reduced edge path of length 2 cannot cross the same edge twice, so entry sum `n + 1`
    forces all entries `≤ 1`.)
  * `Loopless.midas_of_loopless` — **Midas holds for every loopless graph carrying an irreducible
    train track map with entry sum `n + 1` and stretch `μ_n`.**
* `DoubledTriangle.lean` — `midas_dtri`: **the Midas Conjecture for the doubled triangle**
  (`r3v3_01_01_02_02_12`: triangle with both edges at one vertex doubled; rank 3, minimal stretch
  `μ₅ ≈ 1.1673`), via an explicit train track map and its homotopy inverse.

### What we learned / what failed

* The loopless criterion is real but narrow: scanning every loopless graph of rank ≤ 4
  (`results/loopless_scan.out`), the doubled triangle is the **only** one with an entry-sum-`(n+1)`
  map at all. (An entry-sum-`(n+1)` map is an edge slide followed by a graph isomorphism, so
  the graph must be isomorphic to one of its own edge slides.) The natural generalization (a
  `k`-cycle with `k − 1` edges doubled) fails for `k = 4, 5`.
* K₃,₃ and the prism have no entry-sum-`(n+1)` map. K₃,₃ has minimal entry sum 13 with minimal stretch
  there equal to the **plastic number** (same as K₄ and the 3-rose); its complete check up to the
  Ham–Song bound 20 is running (`results/run_K33.out`).
* `search/gen_lean_instance.py` generates the whole Lean proof for any graph satisfying the
  loopless criterion (tested: reproduces a compiling proof for the doubled triangle).

### Next ideas

* Generalize Tetrahedron.lean's kernel-checked finite-range enumeration into a generator. A Python
  simulation of exactly the Lean certificate checks (`search/finite_range_sim.py`) shows all
  leaves certify for three more rank-3 graphs: `r3v2_00_01_01_01` (S* = 6),
  `r3v2_00_01_01_11` (S* = 7), `r3v3_00_01_02_12_12` (S* = 10, needs 6 train-track iterations).
  The exact certificate needs entries that are sums of distinct powers of λ (single powers
  suffice for K₄ but not here).
* `r3v2_00_00_01_11` additionally needs a homotopy-equivalence refutation certificate: it has
  irreducible train track maps with stretch 1.5214 < λ_m = golden ratio that are *not* homotopy
  equivalences.

---

## 2026-12-04 — Milestone 3: generic kernel-checked finite ranges (Lean), three more graphs

### Proved in Lean (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only)

* `FiniteRange.lean` — the exhaustive search of `Tetrahedron.lean`, made generic: any graph
  `mkGraph V n src tgt` and any algebraic lower bound `λ` (root of `xᵈ = ∑ cₖ xᵏ`, `cₖ ≥ 0`).
  Soundness of each certificate is proved once:
  * `notIrrB` (a proper closed edge set ⇒ reducible), `notTTB K` (a backtracking iterate ⇒ not a
    train track), `certR K P Q` (integer Collatz–Wielandt vector ⇒ Perron root ≥ P/Q), `certP`
    (vector over `ℕ[λ]` with `λv ≤ Mv` coefficientwise ⇒ Perron root ≥ λ; `lamStep_of` proves the
    reduction step sound for any root of the polynomial);
  * `check_sound`, and `large_sound` (Ham–Song above the cutoff `S`).
* `search/gen_finite_range.py` emits a complete per-graph proof (candidate map + homotopy inverse,
  train track turns, Hamiltonian cycle, `λ` by the intermediate value theorem, an exact
  eigenvector with a `linear_combination` certificate per row, the path table, and the enumeration
  split into kernel checks of ≤ 3000 leaves each). It first simulates the kernel check in Python
  and refuses to emit if any leaf fails.
* `ThetaLoop.lean` — `midas` for `r3v2_00_01_01_01` (theta graph with a loop at one vertex):
  minimal entry sum 6, minimal stretch ≈ 1.39534, root of `x⁴ = 2x + 1`.
* `DoubleBarbell.lean` — `midas` for `r3v2_00_01_01_11` (two loops joined by a doubled bar):
  minimal entry sum 6, minimal stretch ≈ 1.46557, root of `x³ = x² + 1`.

### What failed and why

* First attempt ran out of memory (15 GB) in the kernel. Two causes, both fixed:
  1. `certP` searched all `(2ᵈ − 1)ⁿ` vectors (up to 50 625 per leaf). Now the generator restricts
     the entry list to the coefficient vectors the simulation actually needed (4–5 entries).
  2. One `decide +kernel` per vertex map accumulates the kernel cache over ~10⁵ leaves. The
     enumeration is now split into many separate theorems (`blk_*`), glued by `blk_split`.

### Search

* K₃,₃: **the conjecture holds** (exhaustive up to the Ham–Song bound 20; minimal entry sum 13,
  minimal stretch the plastic number).

---

## 2026-12-04 — Milestone 4: COUNTEREXAMPLE to the Midas Conjecture

The rank-3 search reported a counterexample on `r3v4_00_01_12_13_23_23`: a loop at `v0`, the
bridge `v0–v1`, and a theta graph on `v1, v2, v3` with a doubled edge `v2–v3`.

* The minimal entry sum is 10. There, the least stretch is the tribonacci constant ≈ 1.83929.
* A train track homotopy equivalence with entry sum **11** has stretch **2cos(π/7) ≈ 1.80194**.

So the least stretch is not attained at the least entry sum.

* The search stopped there; the conjecture's statement is unchanged.
* `search/verify_counterexample.py` re-verified it from scratch. It imports none of the search
  code: own path enumeration, train track checked two ways, homotopy equivalence by Nielsen
  reduction on `π₁`, exact roots. It confirms all 127 204 edge assignments with entry sum ≤ 10.
  Output: `results/verify_counterexample.out`; write-up: `results/COUNTEREXAMPLES.md`.
* Lean formalization (`Counterexample.lean`, generated by `search/gen_counterexample.py`):
  * `HomotopyInverse.lean` — new general criterion `GraphMap.isHomotopyEquiv_of_homotopy`: a graph
    map with a homotopy inverse (`g ∘ f` and `f ∘ g` homotopic to the identity through vertex
    paths) is a homotopy equivalence. Needed because the counterexample map identifies vertices,
    so `isHomotopyEquiv_of_inverse` does not apply.
  * Both maps (entry sums 11 and 10) are proved irreducible expanding train track homotopy
    equivalences; the stretch of the entry-sum-11 map is `< 1.8021` (Collatz–Wielandt upper
    bound, new lemma `perronRoot_le_of_mulVec_le`).
  * Every irreducible expanding train track map with entry sum ≤ 10 has stretch ≥ 1.81 (kernel
    enumeration; certificates `notIrrB`/`notTTB`/`certR` suffice — no homotopy-equivalence
    refutation needed).
  * `not_midas : ¬ MidasConjecture cex` — **proved** (axioms propext, Classical.choice, Quot.sound).

### Other work in this milestone

* `FiniteRange.notHEB` (with `notHEB_eq_false`, `checkHE_sound`): a homotopy-equivalence refutation
  certificate via `H₁(G; 𝔽₂)` (uses `GraphMap.cycles_bijOn`). It is not used by any instance yet.
  It is needed for `r3v2_00_00_01_11`, where non-equivalences beat the golden ratio. That graph
  also needs the new homotopy criterion, since its minimal maps are not vertex-bijective.
* `LoopTriangle.lean` (`r3v3_00_01_02_12_12`, 582k leaves) builds slowly (> 30 min).

### Next ideas (after the counterexample)

* Understand the mechanism: the counterexample graph has a bridge, and the minimal-entry-sum maps
  (tribonacci) lose to an entry-sum-11 map (2cos(π/7)). Do bridgeless graphs satisfy Midas? Every
  bridgeless graph searched (ranks 2–3, and rank 4 as far as it ran) satisfied it.
* Finish the search on `r3v4_01_01_02_13_23_23` and rank 4 (rank 4 was partly done before the stop;
  all graphs completed there hold), restricted to bridgeless graphs, to test that guess.
* `LoopTriangle.lean` (Midas for `r3v3_00_01_02_12_12`) is generated and simulated; its kernel
  check is very slow (~40+ min) and was building at the end of this session.

## 2026-12-05 — Milestone 5: complete picture on the counterexample graph

### What was done
* **Minimal stretch on `r3v4_00_01_12_13_23_23` is the golden ratio `(1+√5)/2`.** It is attained by
  exactly 32 maps (8 transition matrices, at entry sums 12 and 13), well below the
  entry-sum-11 witness `2cos(π/7)`. Details and tables are in `results/COUNTEREXAMPLES.md`.
* **New method: complete search by stretch, with no entry-sum bound.**
  * `search/min_stretch_enum.c` enumerates, per vertex map, every strongly connected integer matrix
    with Perron root `≤ CAP` whose rows are supported on edge sets that could be paths. It prunes
    with Collatz–Wielandt lower bounds, which are monotone in the entries.
  * `search/min_stretch_realize.py` realizes the rows as reduced paths with exact edge counts, then
    tests train track and homotopy equivalence.
  * This avoids the Ham–Song bound (`S* = 39` here, out of reach by entry-sum enumeration). Runtime
    is about 25 min on 4 cores per cap.
* **Results.**
  * `CAP = 1.6`: 0 valid maps.
  * `CAP = (1+√5)/2`: exactly the 32 golden-ratio maps.
  * Cross-check: an independent entry-sum scan with `fastenum` (sums 11–20, cap `2cos(π/7)`) finds
    the same 32 maps.
* **Minimal entry sum is 10.** It is attained by exactly 16 maps (4 matrices), all with stretch
  equal to the tribonacci constant.
* `search/verify_min_stretch.py` independently re-checks all 48 maps (32 + 16) with exact
  arithmetic: `VERIFIED`.

### Caveats / what failed
* The first matrix-enumeration run was single-threaded and hit the 30-minute background limit;
  rerun split into 4 parts.
* The golden-ratio maps send the loop `a` to a conjugate of itself. So the outer automorphism is
  reducible, although the transition matrix is irreducible. This is admissible for the conjecture
  as formalized. Under a variant requiring fully irreducible automorphisms, this graph would need
  re-checking.
* The minimal-stretch result relies on floating-point pruning (margin `1e-6`). It is not
  kernel-checked.

### Next ideas
* Done: `GoldenMap.lean` proves that the golden-ratio map `gMap` (entry sum 12) is an irreducible
  expanding train track homotopy equivalence with stretch `< 1.61811`, and gives `not_midas_golden`
  (gap about 0.19). Two parameters of `gen_counterexample.py`'s template had to change: this matrix
  is primitive only at `M⁸` (not `M⁵`), and the expanding certificate is `certR 5 3 2`.
* Open: a kernel-checked proof that the golden ratio is the *minimum* stretch. This would need a
  Lean version of the matrix enumeration (about 300k leaves; the float pruning would have to
  become exact rational Collatz–Wielandt certificates).
* A subagent (branch `second-counterexample`) is searching for a second counterexample graph:
  `r3v4_01_01_02_13_23_23`, the barbell, then rank 4, using a generalized version of the matrix
  method.

## 2026-12-05 — Milestone 6: a second counterexample; rank 2 and rank 3 complete

* A subagent (branch `second-counterexample`, merged) generalized the matrix enumeration to any
  graph:
  * `search/matenum3.c` enumerates matrices once for all vertex maps, with exact Perron-root
    pruning, row parity and an irreducibility-reachability cut. It reproduces the 32 golden maps
    in 14 s.
  * `search/decide2.py` decides a graph in one run.
  * `search/crosscheck_mat.py` cross-checks against `fastenum` for entry sums up to 15.
* **Second counterexample: `r3v4_01_01_02_13_23_23`** (two bigons joined by two edges; no loop,
  no bridge). Details are in `results/COUNTEREXAMPLE_2.md`.
  * Minimal entry sum 9, where all 32 maps have golden-ratio stretch.
  * Minimal stretch: supergolden `≈ 1.46557`, attained only by 16 maps at entry sum 10 (one
    orbit under the graph's 16 automorphisms).
  * `search/verify_counterexample_2.py` checks it with exact arithmetic, independently of the new
    tools (it exhaustively checks all entry sums ≤ 9): `VERIFIED`. Re-run by the main session
    with the same result.
* **Barbell:** no irreducible expanding train track homotopy equivalence exists (proof sketch in
  `results/SECOND_SEARCH_NOTES.md`, plus a computation up to cap 4). So the conjecture holds
  there vacuously, and **rank 2 is complete**.
* **Rank 3 is complete:** 13 graphs hold, 2 fail.
* The earlier guess that bridges cause the failure is refuted.

### Next ideas
* Lean: formalize the second counterexample with the `gen_counterexample.py` pipeline. Its finite
  range (entry sum ≤ 9) is smaller than the first one's.
* Rank 4 with `decide2.py`.

## 2026-12-05 — Milestone 7: second counterexample in Lean; a third counterexample (rank 4)

* **`Counterexample2.lean`**, generated by `search/gen_counterexample_2.py`, proves
  `not_midas : ¬ MidasConjecture cex` for `r3v4_01_01_02_13_23_23`.
  * The axioms are `propext`, `Classical.choice` and `Quot.sound`.
  * It builds in about 90 s: 256 blocks covering entry sum `≤ 9`, each certified at stretch
    `≥ 1.6`.
  * The template changes: primitivity via `M⁹` and `M⁶`, and expanding certificates at `1.4`.
* **Rank-4 scan** (`search/run_rank4_decide2.py`, 2 jobs, 30 min per graph) found a **third
  counterexample**, `r4v3_00_00_01_11_12_22`, after 3 graphs. Details are in
  `results/COUNTEREXAMPLE_3.md`.
  * It is a chain of vertices joined by two bridges, with loops: tribonacci at the minimal entry
    sum 10, beaten by `2cos(π/7)` at entry sum 13.
  * Independent verification ended `NOT VERIFIED` at first: the naive Nielsen procedure got stuck
    on 448 cases. These are now decided by an independent Stallings folding (none is a homotopy
    equivalence), and the result is `VERIFIED`.
  * **Lesson:** the naive Nielsen check is incomplete. Keep the folding fallback in every
    verifier.

### Next ideas
* Lean for the third counterexample. Its finite range is entry sum `≤ 10` on a 3-vertex graph
  with 4 loops: 71M assignments, so the kernel enumeration would need much better pruning than
  `FiniteRange` (e.g. prune by `notIrrB` on partial assignments).
* Resume the rank-4 scan: 99 graphs left.

## 2026-12-05 — LoopTriangle.lean verified and moved to main

* `LoopTriangle.lean` (Midas **holds** for `r3v3_00_01_02_12_12`, the triangle with a loop and a
  doubled edge) was on `wip/loop-triangle` because its build had never finished. It now builds:
  `lake build LoopTriangle` takes about 56 min, single-threaded kernel enumeration of 137 blocks.
  `#print axioms TrainTrack.LoopTriangle.midas` gives `propext`, `Classical.choice`,
  `Quot.sound`. It is now on main and in the lakefile roots, so a full rebuild from scratch takes
  about an hour longer.

## 2026-12-05 — Milestone 8: rank-4 scan, more counterexamples

* **Rank-4 scan.** `search/run_rank4_decide2.py` now has `--no-stop` and `--reverse` options. A
  forward run and a reverse run go at the same time. Before each graph the driver re-reads every
  log, so the two runs never decide the same graph twice.
  * So far 28 of 102 rank-4 graphs are decided: **4 counterexamples**, 20 where Midas holds, and
    4 timeouts (undecided within 30–60 min).
  * Running log: `results/COUNTEREXAMPLES_RANK4.md`.
* **New counterexamples**, each re-checked by the independent verifier `search/verify_generic.py`:
  * `r4v3_00_00_01_12_12_22`: stretch ≈ 1.57015 (`x⁵−x⁴−x²−1`) at entry sum 11. The least
    stretch at the minimal entry sum 10 is ≈ 1.58439. **VERIFIED.**
  * `r4v3_00_00_01_12_12_12`: the golden ratio at entry sum 13, against `2cos(π/7)` at the
    minimal entry sum 12. **VERIFIED.**
  * `r4v4_00_00_01_12_12_23_33`: the golden ratio at entry sum 15, against ≈ 1.72950 at the
    minimal entry sum 14. Verification is running (an exhaustive range of entry sums `≤ 14`).
* **`verify_generic.py`** reads the graph from `search_log_2.csv` and the witness from
  `COUNTEREXAMPLE_2_RAW.txt`. Besides the monotone partial-Perron cut, it uses a sound *cover
  cut*: if the rows still to be assigned cannot cover every edge, some column will be zero, so
  the matrix is reducible and the branch is cut. On `r4v3_00_00_01_11_12_22` this took the number
  of assignments from 44M down to 1.46M.
* **Observation:** every rank-4 counterexample so far has two loops at one vertex, attached to
  the rest of the graph by a bridge. The pattern is not sufficient: `r4v4_00_00_01_12_13_22_33`
  has it, and Midas holds there.

### Next ideas
* Retry the timed-out graphs with a longer limit, or with `matenum3` split over several parts.
* Test the "two loops plus a bridge" pattern on rank 5 with a targeted search.
