#!/usr/bin/env python3
"""Generate a Lean proof of the Midas Conjecture for a loopless graph that carries an irreducible
train track map with entry sum #E + 1 and stretch factor mu_n (root of x^n - x - 1), via
`TrainTrack.Loopless.midas_of_loopless` (Loopless.lean).

Everything emitted is re-checked by Lean (`decide +kernel` for the finite facts, an explicit
eigenvector for the Perron root); this script only *finds* the certificates:
  * a map f (from the exhaustive search) with entry sum n + 1, charpoly x^n - x - 1 and a
    bijective vertex map;
  * its homotopy inverse g (inverting the free-group automorphism "permutation + one Nielsen
    move");
  * the set of turns taken by iterates of f (closed under Df, no backtracking pair);
  * a Hamiltonian cycle of the transition digraph (for irreducibility);
  * the Perron eigenvector x_i = mu^(n - 1 - d(i)), d(i) = distance from e_i to the branch edge.

Usage: python3 gen_lean_instance.py GRAPHNAME LeanModuleName "Human-readable name" > Module.lean
       (GRAPHNAME as in results/search_log.csv; rank inferred from the name)
"""
import sys
import sympy as sp

from midas_search import G, enumerate_fast, trans_matrix, inv_path
from run_search import graphs_of_rank

X = sp.Symbol("x")


def letter(d):
    return (d >> 1, d % 2 == 0)


def lean_letter(d):
    e, b = letter(d)
    return f"({e}, {'true' if b else 'false'})"


def lean_list(p):
    return "[" + ", ".join(lean_letter(d) for d in p) + "]"


def free_reduce(w):
    st = []
    for d in w:
        if st and st[-1] == d ^ 1:
            st.pop()
        else:
            st.append(d)
    return tuple(st)


def img(emap, d):
    return emap[d >> 1] if d % 2 == 0 else inv_path(emap[d >> 1])


def apply(emap, w):
    out = []
    for d in w:
        out.extend(img(emap, d))
    return free_reduce(out)


def find_inverse(n, emap):
    """Inverse of e -> emap[e] on the free group on the edges, when all images but one are
    single letters and one is a product of two letters."""
    h = {}
    b = [e for e in range(n) if len(emap[e]) == 2]
    if len(b) != 1 or any(len(emap[e]) != 1 for e in range(n) if e != b[0]):
        return None
    b = b[0]
    for e in range(n):
        if e == b:
            continue
        d = emap[e][0]  # f(e) = d  =>  h(d) = e
        if d >> 1 in h:
            return None
        h[d >> 1] = (2 * e,) if d % 2 == 0 else (2 * e + 1,)
    missing = [e for e in range(n) if e not in h]
    if len(missing) != 1:
        return None
    z = missing[0]
    d1, d2 = emap[b]
    # f(e_b) = d1 d2
    if d1 >> 1 == z and d2 >> 1 != z:
        # d1 = f(e_b) d2^-1  =>  h(d1) = e_b h(d2)^-1
        hd2 = h[d2 >> 1] if d2 % 2 == 0 else inv_path(h[d2 >> 1])
        hd1 = free_reduce((2 * b,) + inv_path(hd2))
        h[z] = hd1 if d1 % 2 == 0 else inv_path(hd1)
    elif d2 >> 1 == z and d1 >> 1 != z:
        hd1 = h[d1 >> 1] if d1 % 2 == 0 else inv_path(h[d1 >> 1])
        hd2 = free_reduce(inv_path(hd1) + (2 * b,))
        h[z] = hd2 if d2 % 2 == 0 else inv_path(hd2)
    else:
        return None
    ginv = tuple(free_reduce(h[e]) for e in range(n))
    for e in range(n):
        if apply(ginv, emap[e]) != (2 * e,) or apply(emap, ginv[e]) != (2 * e,):
            return None
    return ginv


def is_path(g, u, w, p):
    for d in p:
        if g.start(d) != u:
            return False
        u = g.finish(d)
    return u == w


def turns_closure(n, emap):
    R = set()
    for d in range(2 * n):
        l = img(emap, d)
        R.update(zip(l, l[1:]))
    stack = list(R)
    while stack:
        x, y = stack.pop()
        t = (img(emap, x)[-1], img(emap, y)[0])
        if t not in R:
            R.add(t)
            stack.append(t)
    if any(x >> 1 == y >> 1 and x != y for x, y in R):
        return None
    return sorted(R)


def find_certificates(g):
    n = g.ne
    want = X ** n - X - 1
    for f in enumerate_fast(g, n + 1, 1e9):
        if len(set(f.phi)) != g.nv:
            continue
        M = trans_matrix(n, f.emap)
        if sp.Matrix(M.tolist()).charpoly(X).as_expr() != want:
            continue
        ginv = find_inverse(n, f.emap)
        if ginv is None:
            continue
        psi = [None] * g.nv
        for v, w in enumerate(f.phi):
            psi[w] = v
        if not all(is_path(g, psi[g.src[e]], psi[g.tgt[e]], ginv[e]) for e in range(n)):
            continue
        if not all(len(p) > 0 and free_reduce(p) == p for p in ginv):
            continue
        R = turns_closure(n, f.emap)
        if R is None:
            continue
        return f, ginv, psi, R, M
    return None


def hamiltonian_cycle(M):
    n = len(M)
    succ = {i: [j for j in range(n) if M[i][j] > 0] for i in range(n)}

    def dfs(path, seen):
        if len(path) == n:
            return path if path[0] in succ[path[-1]] else None
        for j in succ[path[-1]]:
            if j not in seen:
                r = dfs(path + [j], seen | {j})
                if r:
                    return r
        return None

    cyc = dfs([0], {0})
    if cyc is None:
        return None
    nxt = [None] * n
    for a, b in zip(cyc, cyc[1:] + cyc[:1]):
        nxt[a] = b
    return nxt


def eigen_exponents(M):
    n = len(M)
    rows = [sum(r) for r in M]
    b = rows.index(2)
    succ = {i: next(j for j in range(n) if M[i][j] == 1) for i in range(n) if i != b}
    d = {b: 0}
    for i in range(n):
        k, j = 0, i
        while j != b:
            j = succ[j]
            k += 1
        d[i] = k
    return [n - 1 - d[i] for i in range(n)]


def fin_fun(name, dom, cod, values):
    cases = " | ".join(f"{i} => {v}" for i, v in enumerate(values))
    return f"def {name} : Fin {dom} → Fin {cod} | {cases}"


def emit(g, module, human, cert):
    f, ginv, psi, R, M = cert
    n, V = g.ne, g.nv
    M = M.tolist()
    nxt = hamiltonian_cycle(M)
    ex = eigen_exponents(M)
    rows = ";\n     ".join(", ".join(str(x) for x in r) for r in M)
    emap_cases = "\n".join(f"  | {e} => {lean_list(f.emap[e])}" for e in range(n))
    ginv_cases = "\n".join(f"  | {e} => {lean_list(ginv[e])}" for e in range(n))
    turns = ",\n   ".join(f"({lean_letter(x)},{lean_letter(y)})" for x, y in R)
    vec = ", ".join("1" if k == 0 else ("mu" if k == 1 else f"mu ^ {k}") for k in ex)
    zero_idx = ex.index(0)
    edges_doc = "\n".join(f"    e{e} : v{g.src[e]} → v{g.tgt[e]}" for e in range(n))
    fmap_doc = ",  ".join(
        f"e{e} ↦ " + " ".join(f"{'' if d % 2 == 0 else '~'}e{d >> 1}" for d in f.emap[e])
        for e in range(n))
    return f'''import Loopless

open Matrix

/-!
# The Midas Conjecture for {human}

*Generated by `search/gen_lean_instance.py` from the exhaustive search (graph `{g.name}` in
`results/search_log.csv`); every fact below is checked by Lean.*

The graph has vertices `v0 … v{V - 1}` and {n} edges

{edges_doc}

It is loopless. The map `f` (vertex map `{list(f.phi)}`; `~e` is `e` reversed)

    {fmap_doc}

is an irreducible expanding train track homotopy equivalence with entry sum `{n + 1} = #E + 1` and
stretch factor `μ_{n}`, the root of `x^{n} − x − 1`. By `Loopless.midas_of_loopless` the Midas Conjecture
holds (`midas`).
-/

namespace TrainTrack

namespace {module}

{fin_fun("gSrc", n, V, g.src)}
{fin_fun("gTgt", n, V, g.tgt)}

abbrev graph : Graph where
  V := Fin {V}
  E := Fin {n}
  src := gSrc
  tgt := gTgt

instance : Nonempty graph.E := ⟨(0 : Fin {n})⟩

theorem loopless : Loopless.IsLoopless graph := by
  intro e
  fin_cases e <;> decide

{fin_fun("fV", V, V, f.phi)}

def fE : Fin {n} → List (Fin {n} × Bool)
{emap_cases}

{fin_fun("gV", V, V, psi)}

def gE : Fin {n} → List (Fin {n} × Bool)
{ginv_cases}

def redRel (a b : Fin {n} × Bool) : Bool := decide (a.1 = b.1 → a.2 = b.2)

lemma isReduced_of_chainB (l : List (Fin {n} × Bool)) (h : chainB redRel l = true) :
    FreeGroup.IsReduced l :=
  (isChain_of_chainB redRel l h).imp fun _ _ hab => of_decide_eq_true hab

theorem fE_path : ∀ e : Fin {n}, graph.IsPath (fV (gSrc e)) (fV (gTgt e)) (fE e) := by
  decide +kernel
theorem fE_ne_nil : ∀ e : Fin {n}, fE e ≠ [] := by decide +kernel
theorem fE_chain : ∀ e : Fin {n}, chainB redRel (fE e) = true := by decide +kernel
theorem gE_path : ∀ e : Fin {n}, graph.IsPath (gV (gSrc e)) (gV (gTgt e)) (gE e) := by
  decide +kernel
theorem gE_ne_nil : ∀ e : Fin {n}, gE e ≠ [] := by decide +kernel
theorem gE_chain : ∀ e : Fin {n}, chainB redRel (gE e) = true := by decide +kernel

def fMap : GraphMap graph where
  vmap := fV
  emap := fE
  isPath := fE_path
  ne_nil := fE_ne_nil
  isReduced := fun e => isReduced_of_chainB _ (fE_chain e)

def gMap : GraphMap graph where
  vmap := gV
  emap := gE
  isPath := gE_path
  ne_nil := gE_ne_nil
  isReduced := fun e => isReduced_of_chainB _ (gE_chain e)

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

theorem fMap_entrySum : matrixEntrySum fMap.transitionMatrix = {n + 1} := by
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

noncomputable def mu : ℝ := RoseRoots.rosePerronRoot {n} (by norm_num)

lemma mu_spec : 1 < mu ∧ mu ^ {n} - mu - 1 = 0 := RoseRoots.rose_matrix_perron_root {n} (by norm_num)

lemma mu_eq : mu ^ {n} = mu + 1 := by linarith [mu_spec.2]

noncomputable def vec : Fin {n} → ℝ := ![{vec}]

lemma vec_pos : ∀ i, 0 < vec i := by
  have hp : 0 < mu := by linarith [mu_spec.1]
  intro i
  fin_cases i <;> simp [vec] <;> positivity

lemma vec_ne_zero : vec ≠ 0 := by
  intro h
  have := congrFun h {zero_idx}
  simp [vec] at this

lemma eigenvector : (M.map (Nat.cast : ℕ → ℝ)) *ᵥ vec = mu • vec := by
  have h := mu_eq
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M, vec] <;> linarith

lemma fMap_perronRoot : perronRoot fMap.transitionMatrix fMap_irreducible = mu := by
  rw [perronRoot_congr fMap_transitionMatrix]
  exact (perronRoot_unique _ _ vec _ (fun i => (vec_pos i).le) vec_ne_zero eigenvector).symm

theorem fMap_irreducibleTrainTrack : fMap.IsIrreducibleTrainTrack where
  homotopyEquiv := fMap_isHomotopyEquiv
  trainTrack := fMap_isTrainTrack
  irreducible := fMap_irreducible
  expanding := by rw [fMap_perronRoot]; exact mu_spec.1

/-! ## The Midas Conjecture -/

lemma rosePerronRoot_congr {{a b : ℕ}} (h : a = b) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    RoseRoots.rosePerronRoot a ha = RoseRoots.rosePerronRoot b hb := by
  subst h; rfl

/-- **The Midas Conjecture holds for {human}.** -/
theorem midas : MidasConjecture graph := by
  have hc : Fintype.card graph.E = {n} := Fintype.card_fin {n}
  have hn : 3 ≤ Fintype.card graph.E := by rw [hc]; norm_num
  refine Loopless.midas_of_loopless loopless hn fMap fMap_irreducibleTrainTrack
    (by rw [fMap_entrySum, hc]) ?_
  exact fMap_perronRoot.trans (rosePerronRoot_congr hc.symm _ _)

theorem midasMatrix : MidasConjectureMatrix graph :=
  midasConjectureMatrix_of_midasConjecture midas

end {module}

end TrainTrack
'''


def main():
    name, module, human = sys.argv[1], sys.argv[2], sys.argv[3]
    rank = int(name[1]) if name[0] == "r" and name[1].isdigit() else int(sys.argv[4])
    g = next(x for x in graphs_of_rank(rank) if x.name == name)
    loops = any(s == t for s, t in zip(g.src, g.tgt))
    if loops:
        sys.exit("graph has loops; criterion does not apply")
    cert = find_certificates(g)
    if cert is None:
        sys.exit("no suitable map found")
    print(emit(g, module, human, cert))


if __name__ == "__main__":
    main()
