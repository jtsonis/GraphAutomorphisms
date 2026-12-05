#!/usr/bin/env python3
"""Generate `Counterexample2.lean`: a Lean proof that the Midas Conjecture FAILS for the graph
r3v4_01_01_02_13_23_23 (see results/COUNTEREXAMPLE_2.md). Adapted from gen_counterexample.py.

The proof:
  * `fMap` (entry sum 10) is an irreducible expanding train track homotopy equivalence, and its
    stretch factor is < 1466/1000 (Collatz-Wielandt upper bound with an explicit vector);
  * `fminMap` (entry sum 9) is an irreducible expanding train track homotopy equivalence;
  * every irreducible expanding train track map with entry sum <= 9 has stretch >= 16/10
    (kernel-checked enumeration: reducible, or not a train track, or `certR`);
  * hence a map with the least entry sum (<= 9) cannot have the least stretch (<= that of fMap).
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction

import numpy as np

import verify_counterexample_2 as V
sys.modules["verify_counterexample"] = V  # find_homotopy_inverse reads the graph from here
from find_homotopy_inverse import find
from gen_lean_instance import fin_fun, lean_list, lean_letter, turns_closure

S = 9
KT, KR, P, Q = 6, 9, 16, 10       # every map with entry sum <= S: stretch >= P/Q
MU = Fraction(1466, 1000)            # stretch of fMap < MU < P/Q
PHI_MIN = (1, 2, 0, 1)
POW = {"f": 9, "m": 6}               # M^POW > 0 (primitivity)
EXP = {"f": (6, 14, 10), "m": (2, 14, 10)}  # certR K P Q proving stretch >= P/Q > 1


def tt_section(pre, mapname, n, E):
    R = turns_closure(n, E)
    assert R is not None
    turns = ",\n   ".join(f"({lean_letter(x)},{lean_letter(y)})" for x, y in R)
    return f'''def {pre}Turns : List ((Fin {n} × Bool) × (Fin {n} × Bool)) :=
  [{turns}]

def {pre}Rb (x y : Fin {n} × Bool) : Bool := decide ((x, y) ∈ {pre}Turns)

abbrev {pre}R (x y : cex.Letter) : Prop := {pre}Rb x y = true

def {pre}DF (a : cex.Letter) : cex.Letter := ({mapname}.letterImage a).headD a
def {pre}DL (a : cex.Letter) : cex.Letter := ({mapname}.letterImage a).getLastD a

theorem {pre}R_reduced : ∀ (e1 : Fin {n}) (b1 : Bool) (e2 : Fin {n}) (b2 : Bool),
    {pre}R (e1, b1) (e2, b2) → (e1 = e2 → b1 = b2) := by decide +kernel

theorem {pre}R_closed : ∀ (e1 : Fin {n}) (b1 : Bool) (e2 : Fin {n}) (b2 : Bool),
    {pre}R (e1, b1) (e2, b2) → {pre}R ({pre}DL (e1, b1)) ({pre}DF (e2, b2)) := by decide +kernel

theorem {pre}head : ∀ (e : Fin {n}) (b : Bool),
    ({mapname}.letterImage (e, b)).head? = some ({pre}DF (e, b)) := by decide +kernel

theorem {pre}last : ∀ (e : Fin {n}) (b : Bool),
    ({mapname}.letterImage (e, b)).getLast? = some ({pre}DL (e, b)) := by decide +kernel

theorem {pre}ne_nil : ∀ (e : Fin {n}) (b : Bool), {mapname}.letterImage (e, b) ≠ [] := by
  decide +kernel

theorem {pre}chain : ∀ (e : Fin {n}) (b : Bool),
    chainB {pre}Rb ({mapname}.letterImage (e, b)) = true := by decide +kernel

lemma {pre}spec (a : cex.Letter) :
    ({mapname}.letterImage a).IsChain {pre}R ∧
      (∀ y ∈ ({mapname}.letterImage a).head?, y = {pre}DF a) ∧
      (∀ y ∈ ({mapname}.letterImage a).getLast?, y = {pre}DL a) ∧
      {mapname}.letterImage a ≠ [] := by
  rcases a with ⟨e, b⟩
  refine ⟨isChain_of_chainB {pre}Rb _ ({pre}chain e b), ?_, ?_, {pre}ne_nil e b⟩
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [{pre}head] at h
    exact (Option.some.inj h).symm
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [{pre}last] at h
    exact (Option.some.inj h).symm

lemma {pre}mapPath_isChain :
    ∀ l : List cex.Letter, l.IsChain {pre}R → ({mapname}.mapPath l).IsChain {pre}R
  | [], _ => by simp [GraphMap.mapPath_nil]
  | [a], _ => by
    rw [GraphMap.mapPath_cons, GraphMap.mapPath_nil, List.append_nil]
    exact ({pre}spec a).1
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := {pre}mapPath_isChain (b :: l) h.2
    rw [GraphMap.mapPath_cons]
    refine List.isChain_append.mpr ⟨({pre}spec a).1, ih, ?_⟩
    intro x hx y hy
    rw [GraphMap.mapPath_cons, List.head?_append_of_ne_nil _ ({pre}spec b).2.2.2] at hy
    rw [({pre}spec a).2.2.1 x hx, ({pre}spec b).2.1 y hy]
    exact {pre}R_closed a.1 a.2 b.1 b.2 h.1

theorem {mapname}_isTrainTrack : {mapname}.IsTrainTrack := by
  have hchain : ∀ k e, ({mapname}.iterate k e).IsChain {pre}R := by
    intro k e
    induction k with
    | zero => exact List.isChain_singleton _
    | succ k ih =>
      rw [GraphMap.iterate_succ]
      exact {pre}mapPath_isChain _ ih
  intro k e
  exact (hchain k e).imp fun a b h hab => {pre}R_reduced a.1 a.2 b.1 b.2 h hab'''


def map_section(pre, mapname, n, NV, phi, E, H):
    """graph map, homotopy inverse, homotopy equivalence, matrix, irreducibility, expanding"""
    hinv = H
    emap = "\n".join(f"  | {e} => {lean_list(E[e])}" for e in range(n))
    gmap = "\n".join(f"  | {e} => {lean_list(hinv['g'][e])}" for e in range(n))
    hp = "\n".join(f"  | {v} => {lean_list(hinv['h'][v])}" for v in range(NV))
    kp = "\n".join(f"  | {v} => {lean_list(hinv['k'][v])}" for v in range(NV))
    M = V.matrix(E)
    pw = POW[pre]
    kx, px, qx = EXP[pre]
    rows = ";\n     ".join(", ".join(map(str, r)) for r in M)
    return f'''/-! ### `{mapname}` -/

{fin_fun(pre + "V", NV, NV, phi)}

def {pre}E : Fin {n} → List (Fin {n} × Bool)
{emap}

{fin_fun(pre + "InvV", NV, NV, hinv['psi'])}

def {pre}InvE : Fin {n} → List (Fin {n} × Bool)
{gmap}

/-- Paths `v → g (f v)`. -/
def {pre}H : Fin {NV} → List (Fin {n} × Bool)
{hp}

/-- Paths `w → f (g w)`. -/
def {pre}K : Fin {NV} → List (Fin {n} × Bool)
{kp}

theorem {pre}E_path : ∀ e : Fin {n}, cex.IsPath ({pre}V (cSrc e)) ({pre}V (cTgt e)) ({pre}E e) := by
  decide +kernel
theorem {pre}E_ne_nil : ∀ e : Fin {n}, {pre}E e ≠ [] := by decide +kernel
theorem {pre}E_chain : ∀ e : Fin {n}, chainB redRelN ({pre}E e) = true := by decide +kernel
theorem {pre}InvE_path : ∀ e : Fin {n},
    cex.IsPath ({pre}InvV (cSrc e)) ({pre}InvV (cTgt e)) ({pre}InvE e) := by decide +kernel
theorem {pre}InvE_ne_nil : ∀ e : Fin {n}, {pre}InvE e ≠ [] := by decide +kernel
theorem {pre}InvE_chain : ∀ e : Fin {n}, chainB redRelN ({pre}InvE e) = true := by decide +kernel

def {mapname} : GraphMap cex where
  vmap := {pre}V
  emap := {pre}E
  isPath := {pre}E_path
  ne_nil := {pre}E_ne_nil
  isReduced := fun e => FiniteRange.isReduced_of_chainB ({pre}E_chain e)

def {mapname}Inv : GraphMap cex where
  vmap := {pre}InvV
  emap := {pre}InvE
  isPath := {pre}InvE_path
  ne_nil := {pre}InvE_ne_nil
  isReduced := fun e => FiniteRange.isReduced_of_chainB ({pre}InvE_chain e)

theorem {pre}H_path : ∀ v : Fin {NV}, cex.IsPath v ({pre}InvV ({pre}V v)) ({pre}H v) := by
  decide +kernel

theorem {pre}_gf : ∀ e : Fin {n}, FreeGroup.reduce ({mapname}Inv.mapPath ({mapname}.emap e)) =
    FreeGroup.reduce (FreeGroup.invRev ({pre}H (cSrc e)) ++ [(e, true)] ++ {pre}H (cTgt e)) := by
  decide +kernel

theorem {pre}_fg : ∀ e : Fin {n}, FreeGroup.reduce ({mapname}.mapPath ({mapname}Inv.emap e)) =
    FreeGroup.reduce (FreeGroup.invRev ({pre}K (cSrc e)) ++ [(e, true)] ++ {pre}K (cTgt e)) := by
  decide +kernel

theorem {mapname}_isHomotopyEquiv : {mapname}.IsHomotopyEquiv :=
  GraphMap.isHomotopyEquiv_of_homotopy {mapname} {mapname}Inv {pre}H {pre}H_path
    (fun w => FreeGroup.mk ({pre}K w))
    (fun e => GraphMap.freeHom_comp_of_reduce _ _ e _ _ ({pre}_gf e))
    (fun e => GraphMap.freeHom_comp_of_reduce _ _ e _ _ ({pre}_fg e))

{tt_section(pre, mapname, n, E)}

def {pre}M : Matrix (Fin {n}) (Fin {n}) ℕ :=
  !![{rows}]

theorem {pre}_entries (i j : Fin {n}) : ({pre}E i).countP (fun a => a.1 = j) = {pre}M i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma {mapname}_transitionMatrix : {mapname}.transitionMatrix = {pre}M := by
  ext i j
  exact {pre}_entries i j

theorem {mapname}_entrySum : matrixEntrySum {mapname}.transitionMatrix = {sum(map(sum, M))} := by
  rw [{mapname}_transitionMatrix]
  unfold matrixEntrySum
  decide +kernel

def {pre}M{pw} : Matrix (Fin {n}) (Fin {n}) ℕ := {' * '.join([pre + 'M'] * pw)}

theorem {pre}M{pw}_pos : ∀ i j : Fin {n}, 0 < {pre}M{pw} i j := by
  unfold {pre}M{pw}
  decide +kernel

theorem {pre}M_pow_pos (i j : Fin {n}) : 0 < ({pre}M ^ {pw}) i j := by
  have h : {pre}M ^ {pw} = {pre}M{pw} := by simp only [{pre}M{pw}, pow_succ, pow_zero, one_mul]
  rw [h]
  exact {pre}M{pw}_pos i j

lemma {mapname}_irreducible :
    ({mapname}.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [{mapname}_transitionMatrix]
  exact (isIrreducible_nat_iff _).mpr fun i j => ⟨{pw}, by norm_num, {pre}M_pow_pos i j⟩

theorem {pre}_certR : FiniteRange.certR {kx} {px} {qx} {pre}E = true := by decide +kernel

theorem {mapname}_irreducibleTrainTrack : {mapname}.IsIrreducibleTrainTrack where
  homotopyEquiv := {mapname}_isHomotopyEquiv
  trainTrack := {mapname}_isTrainTrack
  irreducible := {mapname}_irreducible
  expanding := by
    have := FiniteRange.certR_sound (lam := {px} / {qx}) (by norm_num) (by norm_num) {mapname}
      {mapname}_irreducible {pre}_certR
    linarith'''


def main():
    n, NV = V.NE, V.NV
    # ---- homotopy inverses ----
    Hf = find(V.PHI, V.F)
    Hm = find(PHI_MIN, V.F_MIN)
    assert Hf and Hm
    # ---- upper bound vector for fMap ----
    M = np.array(V.matrix(V.F), dtype=float)
    w, vecs = np.linalg.eig(M)
    i = int(np.argmax(w.real))
    v = np.abs(vecs[:, i].real)
    x = [int(round(1e6 * t / max(v))) for t in v]
    Mi = V.matrix(V.F)
    assert all(x_ > 0 for x_ in x)
    assert all(Fraction(sum(Mi[r][c] * x[c] for c in range(n))) <= MU * x[r] for r in range(n))
    # ---- simulate the kernel check ----
    from midas_search import reduced_paths
    from run_search import graphs_of_rank
    g = next(x_ for x_ in graphs_of_rank(3) if x_.name == "r3v4_01_01_02_13_23_23")
    assert list(g.src) == V.SRC and list(g.tgt) == V.TGT
    L = S - (n - 1)
    paths = reduced_paths(g, L)
    import finite_range_sim as F
    full = (1 << n) - 1
    fails = []
    phis = list(itertools.product(range(NV), repeat=NV))
    for phi in phis:
        cand = [paths[(phi[V.SRC[e]], phi[V.TGT[e]])] for e in range(n)]

        def rec(k, used, E):
            if k == n:
                if F.lenmask_all(E) != full:
                    return
                if not (F.not_irr(n, E) or F.not_tt(n, E, KT) or F.cert_r(n, E, P, Q, KR)):
                    fails.append((phi, E))
                return
            for p in cand[k]:
                if len(p) > S - (n - 1 - k) - used:
                    break
                rec(k + 1, used + len(p), E + [p])
        rec(0, 0, [])
    assert not fails, fails[:3]

    # ---- path table and blocks ----
    table = []
    for u in range(NV):
        row = []
        for w_ in range(NV):
            byk = [[pp for pp in paths[(u, w_)] if len(pp) == k] for k in range(1, L + 1)]
            row.append("[" + ", ".join("[" + ", ".join(lean_list(pp) for pp in lst) + "]"
                                        for lst in byk) + "]")
        table.append("[" + ",\n    ".join(row) + "]")
    table_s = "[\n  " + ",\n  ".join(table) + "]"
    ls = [f"l{i}" for i in range(n)]
    nest = []
    for k in range(1, n):
        prev = "".join(f" - {ls[j]}.length" for j in range(k))
        nest.append(f"  (candE φ {k} ({S - (n - 1 - k)}{prev})).all fun {ls[k]} =>")
    rest_s = "\n".join(nest)
    llist = ", ".join(ls)

    def count_leaves(cand, k, budget):
        if k == n:
            return 1
        tot = 0
        for pp in cand[k]:
            if len(pp) > budget - (n - 1 - k):
                break
            tot += count_leaves(cand, k + 1, budget - len(pp))
        return tot
    BLOCK = 3000
    lemmas, phi_names = [], []
    for t in phis:
        tn, tl = "_".join(map(str, t)), ", ".join(map(str, t))
        cand = [paths[(t[V.SRC[e]], t[V.TGT[e]])] for e in range(n)]
        c0 = [pp for pp in cand[0] if len(pp) <= L]
        counts = [count_leaves(cand, 1, S - len(pp)) for pp in c0]
        blocks, start, acc = [], 0, 0
        for i_, cnt in enumerate(counts):
            if acc + cnt > BLOCK and i_ > start:
                blocks.append((start, i_ - start))
                start, acc = i_, 0
            acc += cnt
        if start < len(c0):
            blocks.append((start, len(c0) - start))
        names = []
        for bi, (st, ln) in enumerate(blocks):
            nm = f"blk_{tn}_{bi}"
            names.append((nm, st, ln))
            lemmas.append(f"theorem {nm} : blk ![{tl}] {st} {ln} = true := by\n  decide +kernel")
        proof = f"(tail_nil ![{tl}] {len(c0)} (by decide +kernel))"
        for nm, st, ln in reversed(names):
            proof = f"(blk_split ![{tl}] {st} {ln} {nm} {proof})"
        lemmas.append(f"theorem check_{tn} : checkPhi ![{tl}] = true := by\n"
                      f"  have h := {proof}\n  simpa [checkPhi] using h")
        phi_names.append(f"check_{tn}")
    vs = [f"v{i}" for i in range(NV)]
    fins = " ".join(f"<;> fin_cases {v_}" for v_ in vs[1:])
    hl = "\n".join(f"  have h{i} := hl {i}" for i in range(n))
    mems = " ".join(f"_ (mem {i} _ (by omega) (by omega))" for i in range(n))
    gvm = ", ".join(f"g.vmap {i}" for i in range(NV))
    gem = ", ".join(f"g.emap {i}" for i in range(n))
    xvec = ", ".join(str(t) for t in x)

    out = f'''import FiniteRange
import HomotopyInverse

open Matrix

/-!
# A second counterexample to the Midas Conjecture

*Generated by `search/gen_counterexample_2.py`; every fact below is checked by Lean.*

The graph `cex` (`r3v4_01_01_02_13_23_23` in `results/search_log_2.csv`) has rank 3, vertices
`v0 … v3` (all of valence 3) and edges

    e0 : v0 → v1,  e1 : v0 → v1,  e2 : v0 → v2,  e3 : v1 → v3,  e4 : v2 → v3,  e5 : v2 → v3

(two bigons joined by two edges; no loop and no separating edge). It is not isomorphic to the
graph of `Counterexample.lean`.

* `fMap` — `e0 ↦ ē2, e1 ↦ e4 ē3 ē0, e2 ↦ e5, e3 ↦ e0, e4 ↦ ē3, e5 ↦ ē3 ē0 e1` — is an
  irreducible expanding train track homotopy equivalence with entry sum `10` and stretch factor
  `< 1.466` (it is the supergolden ratio `≈ 1.46557`, the root of `x³ = x² + 1`).
* `fminMap` is an irreducible expanding train track homotopy equivalence with entry sum `9`.
* Every irreducible expanding train track map with entry sum `≤ 9` has stretch factor `≥ 1.6`
  (`stretch_ge_of_le_nine`, a kernel-checked enumeration).

So a map with the smallest entry sum (`≤ 9`) cannot also have the smallest stretch factor
(`< 1.466`): **`not_midas : ¬ MidasConjecture cex`.**
-/

namespace TrainTrack

namespace Counterexample2

open FiniteRange

{fin_fun("cSrc", n, NV, V.SRC)}
{fin_fun("cTgt", n, NV, V.TGT)}

abbrev cex : Graph := mkGraph {NV} {n} cSrc cTgt

/-! ## Upper bounds on Perron roots (Collatz–Wielandt) -/

lemma perronRoot_le_of_mulVec_le {{ι : Type*}} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (x : ι → ℝ) (μ : ℝ)
    (hx : ∀ i, 0 < x i) (h : ∀ i, ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ x) i ≤ μ * x i) :
    perronRoot A hA ≤ μ := by
  obtain ⟨-, w, -, -, hw, -, hMw, -⟩ := perronRoot_spec A hA
  set B := A.map (Nat.cast : ℕ → ℝ)
  have hwx : 0 < w ⬝ᵥ x := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Finset.sum_pos (fun j _ => mul_pos (hw j) (hx j)) ⟨i, Finset.mem_univ _⟩
  have key : perronRoot A hA * (w ⬝ᵥ x) = w ⬝ᵥ (B *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMw, smul_dotProduct, smul_eq_mul]
  have hle : w ⬝ᵥ (B *ᵥ x) ≤ μ * (w ⬝ᵥ x) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (h i) (hw i).le
      linarith
  exact le_of_mul_le_mul_right (key ▸ hle) hwx

/-! ## The two maps -/

{map_section("f", "fMap", n, NV, V.PHI, V.F, Hf)}

{map_section("m", "fminMap", n, NV, PHI_MIN, V.F_MIN, Hm)}

/-- `fMap` stretches by less than `1466/1000` (an explicit Collatz–Wielandt vector). -/
theorem fMap_stretch_lt : fMap.stretchFactor fMap_irreducibleTrainTrack < 1466 / 1000 + 1 / 10000 := by
  have hx : ∀ i : Fin {n}, (0 : ℝ) < (![{xvec}] : Fin {n} → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have h := perronRoot_le_of_mulVec_le fMap.transitionMatrix fMap_irreducible
    (![{xvec}] : Fin {n} → ℝ) (1466 / 1000) hx (by
      rw [fMap_transitionMatrix]
      intro i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, fM] <;> norm_num)
  exact lt_of_le_of_lt h (by norm_num)

/-! ## Entry sum `≤ {S}`: stretch `≥ {P}/{Q}` (kernel-checked enumeration) -/

def pathTable : List (List (List (List (List (Fin {n} × Bool))))) := {table_s}

def ptab (u w : Fin {NV}) (k : ℕ) : List (List (Fin {n} × Bool)) :=
  ((pathTable.getD u.val []).getD w.val []).getD (k - 1) []

theorem ptab_complete : PtabComplete cSrc cTgt ptab {L} := by
  unfold PtabComplete
  decide +kernel

/-- Reducible, or not a train track, or Perron root `≥ {P}/{Q}`. -/
def chk (E : Fin {n} → List (Fin {n} × Bool)) : Bool :=
  FiniteRange.notIrrB E || FiniteRange.notTTB {KT} E || FiniteRange.certR {KR} {P} {Q} E

def candE (φ : Fin {NV} → Fin {NV}) (e : Fin {n}) (k : ℕ) : List (List (Fin {n} × Bool)) :=
  FiniteRange.cands ptab (φ (cSrc e)) (φ (cTgt e)) k

def listE (L : List (List (Fin {n} × Bool))) : Fin {n} → List (Fin {n} × Bool) :=
  fun i => L.getD i.val []

def rest (φ : Fin {NV} → Fin {NV}) (l0 : List (Fin {n} × Bool)) : Bool :=
{rest_s}
    !FiniteRange.coverB (n := {n}) (FiniteRange.maskAll (listE [{llist}])) || chk (listE [{llist}])

def checkPhi (φ : Fin {NV} → Fin {NV}) : Bool := (candE φ 0 {L}).all (rest φ)

def blk (φ : Fin {NV} → Fin {NV}) (s t : ℕ) : Bool := (((candE φ 0 {L}).drop s).take t).all (rest φ)

lemma blk_split (φ : Fin {NV} → Fin {NV}) (s t : ℕ) (h1 : blk φ s t = true)
    (h2 : ((candE φ 0 {L}).drop (s + t)).all (rest φ) = true) :
    ((candE φ 0 {L}).drop s).all (rest φ) = true := by
  rw [← List.take_append_drop t ((candE φ 0 {L}).drop s), List.all_append, List.drop_drop]
  rw [blk] at h1
  rw [h1, Bool.true_and]
  simpa [Nat.add_comm] using h2

lemma tail_nil (φ : Fin {NV} → Fin {NV}) (N : ℕ) (h : (candE φ 0 {L}).length ≤ N) :
    ((candE φ 0 {L}).drop N).all (rest φ) = true := by
  rw [List.drop_eq_nil_of_le h]
  rfl

{chr(10).join(chr(10) + l for l in lemmas)}

set_option maxHeartbeats 10000000 in
theorem checkPhi_all ({" ".join(vs)} : Fin {NV}) : checkPhi ![{", ".join(vs)}] = true := by
  fin_cases {vs[0]} {fins}
  exacts [{", ".join(phi_names)}]

theorem leaf (g : GraphMap cex) (h : matrixEntrySum g.transitionMatrix ≤ {S}) :
    FiniteRange.coverB (n := {n}) (FiniteRange.maskAll g.emap) = false ∨ chk g.emap = true := by
  have hsum := entrySum_eq_lenSum g
  rw [lenSum_eq, Fin.sum_univ_six] at hsum
  have hl : ∀ i, 1 ≤ (g.emap i).length := fun i => List.length_pos_iff.mpr (g.ne_nil i)
{hl}
  have mem : ∀ i k, (g.emap i).length ≤ k → k ≤ {L} → g.emap i ∈ candE g.vmap i k :=
    fun i _ hk hkL => FiniteRange.mem_cands cSrc cTgt ptab_complete (g.isPath i) (g.isReduced i)
      (g.ne_nil i) hk hkL
  have hφ : (![{gvm}] : Fin {NV} → Fin {NV}) = g.vmap := by
    funext v
    fin_cases v <;> rfl
  have hc := checkPhi_all {" ".join(f"(g.vmap {i})" for i in range(NV))}
  rw [hφ] at hc
  simp only [checkPhi, rest, List.all_eq_true] at hc
  have hleaf := hc {mems}
  have hE : listE [{gem}] = g.emap := by
    funext i
    fin_cases i <;> rfl
  rw [hE, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hleaf
  exact hleaf

/-- **Every irreducible expanding train track map with entry sum `≤ {S}` stretches by at least
`{P}/{Q}`.** -/
theorem stretch_ge_of_le_nine (g : GraphMap cex) (hg : g.IsIrreducibleTrainTrack)
    (h : matrixEntrySum g.transitionMatrix ≤ {S}) : ({P} / {Q} : ℝ) ≤ g.stretchFactor hg := by
  rcases leaf g h with h' | h'
  · rw [FiniteRange.coverB_eq_true g hg.irreducible] at h'
    exact Bool.noConfusion h'
  · simp only [chk, FiniteRange.notIrrB_eq_false g hg.irreducible,
      FiniteRange.notTTB_eq_false {KT} g hg.trainTrack,
      Bool.false_or] at h'
    have := FiniteRange.certR_sound (lam := ({P} / {Q} : ℝ)) (by norm_num) (by norm_num) g hg.irreducible h'
    exact_mod_cast this

/-! ## The Midas Conjecture fails -/

/-- **The Midas Conjecture is false.** On the graph `cex`, irreducible expanding train track maps
exist, but none has both the smallest entry sum and the smallest stretch factor. -/
theorem not_midas : ¬ MidasConjecture cex := by
  intro hM
  obtain ⟨f0, hf0, hsum, hstr⟩ := hM ⟨fMap, fMap_irreducibleTrainTrack⟩
  have h1 : matrixEntrySum f0.transitionMatrix ≤ {S} :=
    (hsum fminMap fminMap_irreducibleTrainTrack).trans (le_of_eq fminMap_entrySum)
  have h2 := stretch_ge_of_le_nine f0 hf0 h1
  have h3 := hstr fMap fMap_irreducibleTrainTrack
  have h4 := fMap_stretch_lt
  linarith

/-- The matrix-level Midas Conjecture fails too. -/
theorem not_midasMatrix : ¬ MidasConjectureMatrix cex := by
  rw [midasConjectureMatrix_iff]
  exact not_midas

end Counterexample2

end TrainTrack
'''
    print(out)


if __name__ == "__main__":
    main()
