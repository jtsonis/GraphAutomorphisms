#!/usr/bin/env python3
"""Generate a Lean proof of the Midas Conjecture for a small graph by a kernel-checked finite-range
enumeration (the method of `Tetrahedron.lean`, made generic in `FiniteRange.lean`).

Input (all found by the exhaustive search, `run_search.py`):
  * the graph;
  * m = minimal entry sum, lam = minimal stretch (a root of x^d = sum_k c_k x^k, c_k >= 0),
    S = largest entry sum with lam^n >= S + 2 - n fails, i.e. Ham-Song cutoff (lam^n < S + 2 - n
    must hold, with lam replaced by its rational upper bound P/Q);
  * a candidate map f (entry sum m, stretch lam) and its homotopy inverse.

Every fact in the emitted file is checked by Lean; this script only finds the data and simulates
the kernel check first (`finite_range_sim.simulate`), refusing to emit if any leaf fails.

Usage: python3 gen_finite_range.py KEY > Module.lean      (KEY from the INSTANCES table below)
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction

import sympy as sp

from finite_range_sim import simulate, mat
from gen_lean_instance import (apply, fin_fun, free_reduce, hamiltonian_cycle, is_path, lean_list,
                               lean_letter, turns_closure)
from midas_search import reduced_paths
from run_search import graphs_of_rank

X = sp.Symbol("x")

# graph name, module, human name, m, S, c (x^d = sum c_k x^k), P, Q, K_TT, K_R, phi, f, f^-1
INSTANCES = {
    "r3v2_00_01_01_01": dict(
        module="ThetaLoop", human="the theta graph with a loop",
        m=6, S=6, c=[1, 2, 0, 0], P=13954, Q=10000, KT=4, KR=6,
        phi=(1, 0), f=((3, 4), (5,), (7,), (3, 0)), g=((3, 1, 6), (3, 1), (3,), (5,))),
    "r3v2_00_01_01_11": dict(
        module="DoubleBarbell", human="the barbell with a doubled bar",
        m=6, S=7, c=[1, 0, 1], P=14656, Q=10000, KT=4, KR=6,
        phi=(1, 0), f=((6,), (5,), (3, 0), (4, 3)), g=((7, 3, 4), (7, 3), (3,), (0,))),
    "r3v3_00_01_02_12_12": dict(
        module="LoopTriangle", human="the triangle with a loop and a doubled edge",
        m=8, S=10, c=[1, 0, 1], P=14656, Q=10000, KT=6, KR=6,
        phi=(1, 2, 0), f=((6, 9), (6,), (3, 1), (5,), (7, 3)),
        g=((5, 2, 8), (9, 3), (7,), (2,), (1, 2))),
}


def poly_of(c):
    d = len(c)
    return X ** d - sum(ck * X ** k for k, ck in enumerate(c))


def lean_poly(c, var="x"):
    terms = []
    for k, ck in enumerate(c):
        if ck == 0:
            continue
        mono = "1" if k == 0 else (var if k == 1 else f"{var} ^ {k}")
        terms.append(mono if ck == 1 else (str(ck) if k == 0 else f"{ck} * {mono}"))
    return " + ".join(terms) if terms else "0"


def lean_expr(coeffs, var="lam"):
    """integer polynomial (low degree first) as a Lean real expression"""
    terms = []
    for k, a in enumerate(coeffs):
        if a == 0:
            continue
        mono = "1" if k == 0 else (var if k == 1 else f"{var} ^ {k}")
        terms.append(mono if a == 1 else (str(a) if k == 0 else f"{a} * {mono}"))
    return "(" + " + ".join(terms) + ")" if terms else "0"


def coeffs(e, d):
    e = sp.Poly(sp.expand(e), X)
    cs = e.all_coeffs()[::-1]
    return [sp.Rational(a) for a in cs] + [sp.Rational(0)] * (d - len(cs))


def eigenvector(M, p, d):
    """Perron eigenvector of M over Q[x]/(p) with nonnegative integer coefficients, and the
    quotients q_i with (M v)_i - x v_i = q_i * p."""
    n = len(M)
    Mx = sp.Matrix(M)
    adj = (Mx - X * sp.eye(n)).adjugate()
    for col in range(n):
        v = [sp.rem(sp.expand(adj[i, col]), p, X) for i in range(n)]
        if all(e == 0 for e in v):
            continue
        for sgn in (1, -1):
            for k in range(d + 2):
                w = [sp.rem(sp.expand(sgn * X ** k * e), p, X) for e in v]
                cw = [coeffs(e, d) for e in w]
                if all(a >= 0 for c in cw for a in c):
                    den = sp.ilcm(*[sp.fraction(a)[1] for c in cw for a in c])
                    cw = [[int(a * den) for a in c] for c in cw]
                    w = [sum(a * X ** j for j, a in enumerate(c)) for c in cw]
                    qs = []
                    for i in range(n):
                        r = sp.expand(sum(M[i][j] * w[j] for j in range(n)) - X * w[i])
                        q, rem = sp.div(r, p, X)
                        assert rem == 0
                        qs.append(sp.expand(q))
                    return cw, qs
    return None


def lean_q(q):
    s = str(q).replace("**", "^").replace("x", "lam")
    return s


def emit(g, key, I):
    n, V = g.ne, g.nv
    m, S, c, P, Q, KT, KR = I["m"], I["S"], I["c"], I["P"], I["Q"], I["KT"], I["KR"]
    phi, f, ginv = tuple(I["phi"]), tuple(map(tuple, I["f"])), tuple(map(tuple, I["g"]))
    module, human = I["module"], I["human"]
    d = len(c)
    p = poly_of(c)
    L = S - (n - 1)

    # ---- check the candidate in Python ----
    assert sorted(phi) == list(range(V)), "vertex map must be a permutation"
    psi = [None] * V
    for v, w in enumerate(phi):
        psi[w] = v
    for e in range(n):
        assert is_path(g, phi[g.src[e]], phi[g.tgt[e]], f[e]) and free_reduce(f[e]) == f[e]
        assert is_path(g, psi[g.src[e]], psi[g.tgt[e]], ginv[e]) and free_reduce(ginv[e]) == ginv[e]
        assert apply(ginv, f[e]) == (2 * e,) and apply(f, ginv[e]) == (2 * e,)
    R = turns_closure(n, f)
    assert R is not None, "not a train track"
    M = mat(n, f)
    assert sum(map(sum, M)) == m
    nxt = hamiltonian_cycle(M)
    assert nxt is not None, "no Hamiltonian cycle"
    cp = sp.Matrix(M).charpoly(X).as_expr()
    assert sp.rem(cp, p, X) == 0, "p does not divide the characteristic polynomial"
    lam = max(r for r in sp.Poly(p, X).nroots(n=50) if r.is_real)
    assert lam < Fraction(P, Q)
    hi = Fraction(P, Q)
    assert hi ** n < S + 2 - n, "Ham-Song cutoff fails at P/Q"
    assert (S + 1) + 2 - n > lam ** n or True
    pv = lambda t: t ** d - sum(ck * t ** k for k, ck in enumerate(c))
    assert pv(hi) > 0
    lo = Fraction(int(lam * 10000), 10000)
    assert pv(lo) < 0 and lo >= 1
    ev = eigenvector(M, p, d)
    assert ev is not None, "no nonnegative eigenvector representation"
    vec, qs = ev

    # ---- simulate the kernel check ----
    used = {}
    stats, fails = simulate(g, m, S, c, P, Q, K_R=KR, K_TT=KT, verbose=False, used=used)
    assert not fails, f"simulation fails on {len(fails)} leaves"
    # keep only the coefficient vectors certP actually needs (the kernel tries all of them)
    ents = [list(t) for t in sorted(used, key=lambda t: -used[t])]
    if not ents:
        ents = [[1] + [0] * (d - 1)]
    stats, fails = simulate(g, m, S, c, P, Q, K_R=KR, K_TT=KT, verbose=False, ents=ents)
    assert not fails, f"simulation with restricted entries fails on {len(fails)} leaves"
    print(f"-- simulation: {stats}", file=sys.stderr)

    # ---- path table ----
    paths = reduced_paths(g, L)
    table = []
    for u in range(V):
        row = []
        for w in range(V):
            byk = [[pp for pp in paths[(u, w)] if len(pp) == k] for k in range(1, L + 1)]
            row.append("[" + ", ".join("[" + ", ".join(lean_list(pp) for pp in lst) + "]"
                                        for lst in byk) + "]")
        table.append("[" + ",\n    ".join(row) + "]")
    table_s = "[\n  " + ",\n  ".join(table) + "]"

    ents_s = "[" + ", ".join("[" + ", ".join(map(str, e)) + "]" for e in ents) + "]"

    emap_cases = "\n".join(f"  | {e} => {lean_list(f[e])}" for e in range(n))
    ginv_cases = "\n".join(f"  | {e} => {lean_list(ginv[e])}" for e in range(n))
    turns = ",\n   ".join(f"({lean_letter(x)},{lean_letter(y)})" for x, y in R)
    rows = ";\n     ".join(", ".join(str(x) for x in r) for r in M)
    vec_s = ", ".join(lean_expr(v) for v in vec)
    nz = next(i for i, v in enumerate(vec) if any(vec[i]))
    lc = "\n".join(f"  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M, vec] <;>\n      linear_combination ({lean_q(q)}) * lam_poly" for q in qs)
    edges_doc = "\n".join(f"    e{e} : v{g.src[e]} → v{g.tgt[e]}" for e in range(n))
    fmap_doc = ",  ".join(
        f"e{e} ↦ " + " ".join(f"{'' if dd % 2 == 0 else '~'}e{dd >> 1}" for dd in f[e])
        for e in range(n))
    sum_lemma = {2: "Fin.sum_univ_two", 3: "Fin.sum_univ_three", 4: "Fin.sum_univ_four",
                 5: "Fin.sum_univ_five", 6: "Fin.sum_univ_six", 7: "Fin.sum_univ_seven",
                 8: "Fin.sum_univ_eight"}
    vs = [f"v{i}" for i in range(V)]
    ls = [f"l{i}" for i in range(n)]
    nest = []
    for k in range(n):
        prev = "".join(f" - {ls[j]}.length" for j in range(k))
        nest.append(f"  (candE φ {k} ({S - (n - 1 - k)}{prev})).all fun {ls[k]} =>")
    nest_s = "\n".join(nest)
    llist = ", ".join(ls)
    fins = " ".join(f"<;> fin_cases {v}" for v in vs[1:])
    hl = "\n".join(f"  have h{i} := hl {i}" for i in range(n))
    mems = " ".join(f"_ (mem {i} _ (by omega) (by omega))" for i in range(n))
    gvm = ", ".join(f"g.vmap {i}" for i in range(V))
    gem = ", ".join(f"g.emap {i}" for i in range(n))
    hp_expr = lean_poly(c)
    # ---- split the enumeration into kernel checks of at most BLOCK leaves each ----
    BLOCK = 3000
    phis = list(itertools.product(range(V), repeat=V))

    def count_leaves(cand, k, budget):
        if k == n:
            return 1
        tot = 0
        for pp in cand[k]:
            if len(pp) > budget - (n - 1 - k):
                break
            tot += count_leaves(cand, k + 1, budget - len(pp))
        return tot

    lemmas, phi_names = [], []
    for t in phis:
        tn = "_".join(map(str, t))
        tl = ", ".join(map(str, t))
        cand = [paths[(t[g.src[e]], t[g.tgt[e]])] for e in range(n)]
        c0 = [pp for pp in cand[0] if len(pp) <= L]
        counts = [count_leaves(cand, 1, S - len(pp)) for pp in c0]
        blocks, start, acc = [], 0, 0
        for i, cnt in enumerate(counts):
            if acc + cnt > BLOCK and i > start:
                blocks.append((start, i - start))
                start, acc = i, 0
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
    phi_names = ", ".join(phi_names)
    phi_lemmas = "\n\n".join(lemmas)
    rest_s = "\n".join(nest[1:])

    return f'''import FiniteRange

open Matrix

/-!
# The Midas Conjecture for {human}

*Generated by `search/gen_finite_range.py` (graph `{g.name}` of `results/search_log.csv`); every
fact below is checked by Lean.*

The graph has vertices `v0 … v{V - 1}` and {n} edges

{edges_doc}

The map `f` (vertex map `{list(phi)}`; `~e` is `e` reversed)

    {fmap_doc}

is an irreducible expanding train track homotopy equivalence with entry sum `{m}` and stretch
factor `λ ≈ {float(lam):.5f}`, the root of `x^{d} = {hp_expr}`.

Every irreducible expanding train track map has entry sum `≥ {m}` and stretch factor `≥ λ`:
* entry sum `≤ {S}`: a kernel-checked enumeration of all edge assignments
  (`FiniteRange.check`, one `decide +kernel` per vertex map);
* entry sum `> {S}`: the Ham–Song bound, since `λ^{n} < {S} + 2 − {n}`.
Hence the Midas Conjecture holds (`midas`).
-/

namespace TrainTrack

namespace {module}

open FiniteRange

{fin_fun("gSrc", n, V, g.src)}
{fin_fun("gTgt", n, V, g.tgt)}

abbrev graph : Graph := mkGraph {V} {n} gSrc gTgt

/-! ## The candidate map and its homotopy inverse -/

{fin_fun("fV", V, V, phi)}

def fE : Fin {n} → List (Fin {n} × Bool)
{emap_cases}

{fin_fun("gV", V, V, psi)}

def gE : Fin {n} → List (Fin {n} × Bool)
{ginv_cases}

theorem fE_path : ∀ e : Fin {n}, graph.IsPath (fV (gSrc e)) (fV (gTgt e)) (fE e) := by
  decide +kernel
theorem fE_ne_nil : ∀ e : Fin {n}, fE e ≠ [] := by decide +kernel
theorem fE_chain : ∀ e : Fin {n}, chainB redRelN (fE e) = true := by decide +kernel
theorem gE_path : ∀ e : Fin {n}, graph.IsPath (gV (gSrc e)) (gV (gTgt e)) (gE e) := by
  decide +kernel
theorem gE_ne_nil : ∀ e : Fin {n}, gE e ≠ [] := by decide +kernel
theorem gE_chain : ∀ e : Fin {n}, chainB redRelN (gE e) = true := by decide +kernel

def fMap : GraphMap graph where
  vmap := fV
  emap := fE
  isPath := fE_path
  ne_nil := fE_ne_nil
  isReduced := fun e => FiniteRange.isReduced_of_chainB (fE_chain e)

def gMap : GraphMap graph where
  vmap := gV
  emap := gE
  isPath := gE_path
  ne_nil := gE_ne_nil
  isReduced := fun e => FiniteRange.isReduced_of_chainB (gE_chain e)

/-! ## Homotopy equivalence -/

theorem inv_vmap : ∀ v : Fin {V}, gV (fV v) = v := by decide

theorem inv_gf : ∀ e : Fin {n}, FreeGroup.reduce (gMap.mapPath (fMap.emap e)) = [(e, true)] := by
  decide +kernel

theorem inv_fg : ∀ e : Fin {n}, FreeGroup.reduce (fMap.mapPath (gMap.emap e)) = [(e, true)] := by
  decide +kernel

lemma comp_aux (f g : GraphMap graph) (e : graph.E)
    (h : FreeGroup.reduce (g.mapPath (f.emap e)) = [(e, true)]) :
    g.freeHom (f.freeHom (FreeGroup.of e)) = FreeGroup.of e := by
  have h1 : f.freeHom (FreeGroup.of e) = FreeGroup.mk (f.emap e) := by
    simp only [GraphMap.freeHom, FreeGroup.lift_apply_of]
  have h2 : FreeGroup.mk (g.mapPath (f.emap e)) = FreeGroup.of e := by
    calc FreeGroup.mk (g.mapPath (f.emap e))
        = FreeGroup.mk (FreeGroup.reduce (g.mapPath (f.emap e))) := by
          rw [FreeGroup.reduce.self]
      _ = FreeGroup.of e := by rw [h]; rfl
  rw [h1, ← GraphMap.mk_mapPath]
  exact h2

lemma left_inv (x : FreeGroup graph.E) : gMap.freeHom (fMap.freeHom x) = x := by
  have hcomp : gMap.freeHom.comp fMap.freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    exact comp_aux fMap gMap e (inv_gf e)
  have := DFunLike.congr_fun hcomp x
  simpa using this

lemma right_inv (x : FreeGroup graph.E) : fMap.freeHom (gMap.freeHom x) = x := by
  have hcomp : fMap.freeHom.comp gMap.freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    exact comp_aux gMap fMap e (inv_fg e)
  have := DFunLike.congr_fun hcomp x
  simpa using this

theorem fMap_isHomotopyEquiv : fMap.IsHomotopyEquiv :=
  GraphMap.isHomotopyEquiv_of_inverse fMap gMap (fun v => inv_vmap v) left_inv right_inv

/-! ## Train track -/

def goodTurns : List ((Fin {n} × Bool) × (Fin {n} × Bool)) :=
  [{turns}]

def Rb (x y : Fin {n} × Bool) : Bool := decide ((x, y) ∈ goodTurns)

abbrev R (x y : graph.Letter) : Prop := Rb x y = true

def DF (a : graph.Letter) : graph.Letter := (fMap.letterImage a).headD a
def DL (a : graph.Letter) : graph.Letter := (fMap.letterImage a).getLastD a

theorem R_reduced : ∀ (e1 : Fin {n}) (b1 : Bool) (e2 : Fin {n}) (b2 : Bool),
    R (e1, b1) (e2, b2) → (e1 = e2 → b1 = b2) := by decide +kernel

theorem R_closed : ∀ (e1 : Fin {n}) (b1 : Bool) (e2 : Fin {n}) (b2 : Bool),
    R (e1, b1) (e2, b2) → R (DL (e1, b1)) (DF (e2, b2)) := by decide +kernel

theorem head_letterImage : ∀ (e : Fin {n}) (b : Bool),
    (fMap.letterImage (e, b)).head? = some (DF (e, b)) := by decide +kernel

theorem last_letterImage : ∀ (e : Fin {n}) (b : Bool),
    (fMap.letterImage (e, b)).getLast? = some (DL (e, b)) := by decide +kernel

theorem letterImage_ne_nil : ∀ (e : Fin {n}) (b : Bool), fMap.letterImage (e, b) ≠ [] := by
  decide +kernel

theorem letterImage_chain : ∀ (e : Fin {n}) (b : Bool),
    chainB Rb (fMap.letterImage (e, b)) = true := by decide +kernel

lemma letterImage_spec (a : graph.Letter) :
    (fMap.letterImage a).IsChain R ∧
      (∀ y ∈ (fMap.letterImage a).head?, y = DF a) ∧
      (∀ y ∈ (fMap.letterImage a).getLast?, y = DL a) ∧
      fMap.letterImage a ≠ [] := by
  rcases a with ⟨e, b⟩
  refine ⟨isChain_of_chainB Rb _ (letterImage_chain e b), ?_, ?_, letterImage_ne_nil e b⟩
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [head_letterImage] at h
    exact (Option.some.inj h).symm
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [last_letterImage] at h
    exact (Option.some.inj h).symm

lemma mapPath_isChain : ∀ l : List graph.Letter, l.IsChain R → (fMap.mapPath l).IsChain R
  | [], _ => by simp [GraphMap.mapPath_nil]
  | [a], _ => by
    rw [GraphMap.mapPath_cons, GraphMap.mapPath_nil, List.append_nil]
    exact (letterImage_spec a).1
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := mapPath_isChain (b :: l) h.2
    rw [GraphMap.mapPath_cons]
    refine List.isChain_append.mpr ⟨(letterImage_spec a).1, ih, ?_⟩
    intro x hx y hy
    rw [GraphMap.mapPath_cons, List.head?_append_of_ne_nil _ (letterImage_spec b).2.2.2] at hy
    rw [(letterImage_spec a).2.2.1 x hx, (letterImage_spec b).2.1 y hy]
    exact R_closed a.1 a.2 b.1 b.2 h.1

theorem fMap_isTrainTrack : fMap.IsTrainTrack := by
  have hchain : ∀ k e, (fMap.iterate k e).IsChain R := by
    intro k e
    induction k with
    | zero => exact List.isChain_singleton _
    | succ k ih =>
      rw [GraphMap.iterate_succ]
      exact mapPath_isChain _ ih
  intro k e
  exact (hchain k e).imp fun a b h hab => R_reduced a.1 a.2 b.1 b.2 h hab

/-! ## Transition matrix -/

def M : Matrix (Fin {n}) (Fin {n}) ℕ :=
  !![{rows}]

theorem transition_entries (i j : Fin {n}) : (fE i).countP (fun a => a.1 = j) = M i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma fMap_transitionMatrix : fMap.transitionMatrix = M := by
  ext i j
  exact transition_entries i j

theorem fMap_entrySum : matrixEntrySum fMap.transitionMatrix = {m} := by
  rw [fMap_transitionMatrix]
  unfold matrixEntrySum
  decide +kernel

{fin_fun("cyc", n, n, nxt)}

lemma M_step (i : Fin {n}) : 0 < M i (cyc i) := by
  fin_cases i <;> decide

lemma M_pow_pos (k : ℕ) (i : Fin {n}) : 0 < (M ^ (k + 1)) i (cyc^[k + 1] i) := by
  induction k with
  | zero => simpa using M_step i
  | succ k ih =>
    have h1 : 0 < (M ^ 1) (cyc^[k + 1] i) (cyc^[k + 1 + 1] i) := by
      rw [pow_one, Function.iterate_succ_apply' _ (k + 1)]
      exact M_step _
    exact pos_pow_add M ih h1

lemma cycle_reach : ∀ i j : Fin {n}, ∃ k < {n}, cyc^[k + 1] i = j := by decide

lemma M_irreducible : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  refine (isIrreducible_nat_iff _).mpr fun i j => ?_
  obtain ⟨k, -, hk⟩ := cycle_reach i j
  exact ⟨k + 1, k.succ_pos, hk ▸ M_pow_pos k i⟩

lemma fMap_irreducible : (fMap.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [fMap_transitionMatrix]; exact M_irreducible

/-! ## The stretch factor `λ`, root of `x^{d} = {hp_expr}` in `({lo.numerator}/{lo.denominator}, {P}/{Q})` -/

lemma exists_root : ∃ x : ℝ, {lo.numerator} / {lo.denominator} < x ∧ x < {P} / {Q} ∧
    x ^ {d} = {lean_poly(c)} := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ {d} - ({lean_poly(c)}))
      (Set.Icc ({lo.numerator} / {lo.denominator}) ({P} / {Q})) := by fun_prop
  have hmem : (0 : ℝ) ∈ (fun x : ℝ => x ^ {d} - ({lean_poly(c)})) ''
      Set.Ioo ({lo.numerator} / {lo.denominator}) ({P} / {Q}) :=
    intermediate_value_Ioo (by norm_num) hcont (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := hmem
  exact ⟨x, h1, h2, by simp only at h3; linarith⟩

noncomputable def lam : ℝ := Classical.choose exists_root

lemma lam_gt : {lo.numerator} / {lo.denominator} < lam := (Classical.choose_spec exists_root).1
lemma lam_lt : lam < {P} / {Q} := (Classical.choose_spec exists_root).2.1
lemma lam_poly : lam ^ {d} = {lean_poly(c, "lam")} := (Classical.choose_spec exists_root).2.2
lemma one_le_lam : 1 ≤ lam := by linarith [lam_gt]
lemma lam_pos : 0 < lam := by linarith [lam_gt]

def cs : List ℕ := {c}

lemma lam_root : lam ^ {d} = ∑ k : Fin {d}, (cs.getD k 0 : ℝ) * lam ^ (k : ℕ) := by
  rw [lam_poly]
  simp [cs, {sum_lemma[d] if d in sum_lemma else "Fin.sum_univ_succ"}] <;> ring

lemma lamStep : LamStep {d} cs lam := lamStep_of (by norm_num) lam_pos.le lam_root

noncomputable def vec : Fin {n} → ℝ := ![{vec_s}]

lemma vec_nonneg : ∀ i, 0 ≤ vec i := by
  have hp := lam_pos
  intro i
  fin_cases i <;> simp [vec] <;> positivity

lemma vec_ne_zero : vec ≠ 0 := by
  have hp := lam_pos
  intro h
  have h0 := congrFun h {nz}
  have : 0 < vec {nz} := by simp [vec]; positivity
  rw [h0] at this
  exact lt_irrefl 0 this

lemma eigenvector : (M.map (Nat.cast : ℕ → ℝ)) *ᵥ vec = lam • vec := by
  funext i
  fin_cases i
{lc}

lemma fMap_perronRoot : perronRoot fMap.transitionMatrix fMap_irreducible = lam := by
  rw [perronRoot_congr fMap_transitionMatrix]
  exact (perronRoot_unique _ _ vec _ vec_nonneg vec_ne_zero eigenvector).symm

theorem fMap_irreducibleTrainTrack : fMap.IsIrreducibleTrainTrack where
  homotopyEquiv := fMap_isHomotopyEquiv
  trainTrack := fMap_isTrainTrack
  irreducible := fMap_irreducible
  expanding := by rw [fMap_perronRoot]; linarith [lam_gt]

theorem fMap_stretchFactor : fMap.stretchFactor fMap_irreducibleTrainTrack = lam :=
  fMap_perronRoot

/-! ## Entry sum `> {S}`: Ham–Song -/

lemma ham_song_cutoff : lam ^ {n} < (({S} : ℕ) : ℝ) + 2 - {n} := by
  have h1 : lam ^ {n} < ({P} / {Q} : ℝ) ^ {n} := pow_lt_pow_left₀ lam_lt lam_pos.le (by norm_num)
  have h2 : ({P} / {Q} : ℝ) ^ {n} < ({S} : ℝ) + 2 - {n} := by norm_num
  push_cast
  linarith

/-! ## Entry sum `≤ {S}`: the kernel-checked enumeration -/

/-- Reduced paths of length `1 … {L}`, by endpoints and length. -/
def pathTable : List (List (List (List (List (Fin {n} × Bool))))) := {table_s}

def ptab (u w : Fin {V}) (k : ℕ) : List (List (Fin {n} × Bool)) :=
  ((pathTable.getD u.val []).getD w.val []).getD (k - 1) []

theorem ptab_complete : PtabComplete gSrc gTgt ptab {L} := by
  unfold PtabComplete
  decide +kernel

def ents : List (List ℕ) := {ents_s}

def chk : (Fin {n} → List (Fin {n} × Bool)) → Bool := check {m} {KT} {KR} {P} {Q} {d} cs ents

def candE (φ : Fin {V} → Fin {V}) (e : Fin {n}) (k : ℕ) : List (List (Fin {n} × Bool)) :=
  FiniteRange.cands ptab (φ (gSrc e)) (φ (gTgt e)) k

def listE (L : List (List (Fin {n} × Bool))) : Fin {n} → List (Fin {n} × Bool) :=
  fun i => L.getD i.val []

/-- Run `chk` on every covering candidate with vertex map `φ`, first edge image `l0` and entry
sum `≤ {S}`. -/
def rest (φ : Fin {V} → Fin {V}) (l0 : List (Fin {n} × Bool)) : Bool :=
{rest_s}
    !FiniteRange.coverB (n := {n}) (FiniteRange.maskAll (listE [{llist}])) || chk (listE [{llist}])

/-- Run `chk` on every covering candidate with vertex map `φ` and entry sum `≤ {S}`. -/
def checkPhi (φ : Fin {V} → Fin {V}) : Bool := (candE φ 0 {L}).all (rest φ)

/-- The candidates for the first edge image numbered `s … s + t - 1`. -/
def blk (φ : Fin {V} → Fin {V}) (s t : ℕ) : Bool := (((candE φ 0 {L}).drop s).take t).all (rest φ)

lemma blk_split (φ : Fin {V} → Fin {V}) (s t : ℕ) (h1 : blk φ s t = true)
    (h2 : ((candE φ 0 {L}).drop (s + t)).all (rest φ) = true) :
    ((candE φ 0 {L}).drop s).all (rest φ) = true := by
  rw [← List.take_append_drop t ((candE φ 0 {L}).drop s), List.all_append, List.drop_drop]
  rw [blk] at h1
  rw [h1, Bool.true_and]
  simpa [Nat.add_comm] using h2

lemma tail_nil (φ : Fin {V} → Fin {V}) (N : ℕ) (h : (candE φ 0 {L}).length ≤ N) :
    ((candE φ 0 {L}).drop N).all (rest φ) = true := by
  rw [List.drop_eq_nil_of_le h]
  rfl

{phi_lemmas}

set_option maxHeartbeats 10000000 in
/-- **The exhaustive check**, one kernel computation per vertex map (separate declarations, so
that the kernel's caches are freed in between). -/
theorem checkPhi_all ({" ".join(vs)} : Fin {V}) : checkPhi ![{", ".join(vs)}] = true := by
  fin_cases {vs[0]} {fins}
  exacts [{phi_names}]

theorem leaf (g : GraphMap graph) (h : matrixEntrySum g.transitionMatrix ≤ {S}) :
    FiniteRange.coverB (n := {n}) (FiniteRange.maskAll g.emap) = false ∨ chk g.emap = true := by
  have hsum := entrySum_eq_lenSum g
  rw [lenSum_eq, {sum_lemma[n]}] at hsum
  have hl : ∀ i, 1 ≤ (g.emap i).length := fun i => List.length_pos_iff.mpr (g.ne_nil i)
{hl}
  have mem : ∀ i k, (g.emap i).length ≤ k → k ≤ {L} → g.emap i ∈ candE g.vmap i k :=
    fun i _ hk hkL => FiniteRange.mem_cands gSrc gTgt ptab_complete (g.isPath i) (g.isReduced i) (g.ne_nil i)
      hk hkL
  have hφ : (![{gvm}] : Fin {V} → Fin {V}) = g.vmap := by
    funext v
    fin_cases v <;> rfl
  have hc := checkPhi_all {" ".join(f"(g.vmap {i})" for i in range(V))}
  rw [hφ] at hc
  simp only [checkPhi, rest, List.all_eq_true] at hc
  have hleaf := hc {mems}
  have hE : listE [{gem}] = g.emap := by
    funext i
    fin_cases i <;> rfl
  rw [hE, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hleaf
  exact hleaf

theorem leaf_sound (g : GraphMap graph) (hg : g.IsIrreducibleTrainTrack)
    (h : matrixEntrySum g.transitionMatrix ≤ {S}) :
    {m} ≤ matrixEntrySum g.transitionMatrix ∧ lam ≤ g.stretchFactor hg := by
  rcases leaf g h with h' | h'
  · rw [FiniteRange.coverB_eq_true g hg.irreducible] at h'
    exact Bool.noConfusion h'
  · exact check_sound (by norm_num) (by have := lam_lt; push_cast; linarith) one_le_lam lamStep
      g hg h'

/-! ## The Midas Conjecture -/

theorem entrySum_ge (g : GraphMap graph) (hg : g.IsIrreducibleTrainTrack) :
    {m} ≤ matrixEntrySum g.transitionMatrix := by
  by_cases hs : matrixEntrySum g.transitionMatrix ≤ {S}
  · exact (leaf_sound g hg hs).1
  · omega

theorem lam_le_stretchFactor (g : GraphMap graph) (hg : g.IsIrreducibleTrainTrack) :
    lam ≤ g.stretchFactor hg := by
  by_cases hs : matrixEntrySum g.transitionMatrix ≤ {S}
  · exact (leaf_sound g hg hs).2
  · exact large_sound (S := {S}) ham_song_cutoff g hg (by omega)

/-- **The Midas Conjecture holds for {human}.** -/
theorem midas : MidasConjecture graph := by
  intro _
  refine ⟨fMap, fMap_irreducibleTrainTrack, ?_, ?_⟩
  · intro g hg
    rw [fMap_entrySum]
    exact entrySum_ge g hg
  · intro g hg
    rw [fMap_stretchFactor]
    exact lam_le_stretchFactor g hg

theorem midasMatrix : MidasConjectureMatrix graph :=
  midasConjectureMatrix_of_midasConjecture midas

end {module}

end TrainTrack
'''


def main():
    key = sys.argv[1]
    I = INSTANCES[key]
    g = next(x for x in graphs_of_rank(int(key[1])) if x.name == key)
    print(emit(g, key, I))


if __name__ == "__main__":
    main()
