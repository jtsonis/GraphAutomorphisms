import HamSongLemma
import Mathlib.GroupTheory.FreeGroup.Reduce

open Matrix

/-!
# Train track maps on finite graphs

This file sets up combinatorial graph maps on an arbitrary finite graph, their transition
matrices, the train track property and homotopy equivalence.

## Conventions

* A `Graph` stores each geometric edge once, with a chosen orientation (`src`, `tgt`).
  Loops and multiple edges are allowed.
* An oriented edge (a `Letter`) is `(e, true)` (forwards) or `(e, false)` (backwards). This is
  exactly Mathlib's `FreeGroup` letter type, so `FreeGroup.reduce`, `FreeGroup.IsReduced` and
  `FreeGroup.invRev` act directly on edge paths.
* Transition matrices use the row convention of `HamSongLemma`: `M e e'` is the number of times
  the image of `e` crosses `e'`.

## Main definitions

* `Graph`, `Graph.IsPath`, `GraphMap`
* `GraphMap.transitionMatrix`, `GraphMap.signedMatrix`
* `GraphMap.IsTrainTrack`, `GraphMap.IsHomotopyEquiv`, `GraphMap.IsIrreducibleTrainTrack`
* `IsValidTransition`: necessary conditions on the transition matrix of an irreducible expanding
  homotopy equivalence, phrased without the map (generalizes `IsValidRoseTransition`)

## Main results

* `card_succ_le_entrySum`: on any graph, a valid matrix has entry sum `≥ #edges + 1`
* `GraphMap.cycles_bijOn`: a homotopy equivalence induces a bijection on the cycle space `H₁`
* `isValidTransition_of_homotopyEquiv`: honest maps give valid matrices

Results for particular graphs live in `RoseTheorem.lean` (the `n`-rose) and `OnionTheorem.lean`
(the `n`-onion).
-/

namespace TrainTrack

/-! ## Irreducible expanding `ℕ`-matrices on any index type -/

section General

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- An irreducible `ℕ`-matrix with Perron root `> 1` has entry sum at least `card ι + 1`.
(Generalizes `RoseTheorem.entrySum_lower`.) -/
lemma card_succ_le_entrySum (M : Matrix ι ι ℕ)
    (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (hexp : 1 < perronRoot M hM) :
    Fintype.card ι + 1 ≤ matrixEntrySum M := by
  have hge : ∀ i, 1 ≤ outDeg M i := fun i => one_le_outDeg M ((isIrreducible_nat_iff M).mp hM) i
  have hdef : matrixEntrySum M = ∑ i, outDeg M i := rfl
  have hcard : Fintype.card ι ≤ ∑ i, outDeg M i := by
    calc Fintype.card ι = ∑ _i : ι, 1 := by simp
      _ ≤ ∑ i, outDeg M i := Finset.sum_le_sum fun i _ => hge i
  by_contra hlt
  have hone : ∀ i, outDeg M i = 1 := by
    intro i
    by_contra hne
    have : Fintype.card ι < ∑ j, outDeg M j := by
      calc Fintype.card ι = ∑ _j : ι, 1 := by simp
        _ < ∑ j, outDeg M j := Finset.sum_lt_sum (fun j _ => hge j)
            ⟨i, Finset.mem_univ i, by have := hge i; omega⟩
    omega
  have heig : (M.map (Nat.cast : ℕ → ℝ)) *ᵥ (fun _ => (1 : ℝ)) =
      (1 : ℝ) • (fun _ => (1 : ℝ)) := by
    funext i
    have h' : ((∑ j, M i j : ℕ) : ℝ) = 1 := by
      rw [show ∑ j, M i j = 1 from hone i, Nat.cast_one]
    have h'' : ∑ j, (M i j : ℝ) = 1 := by exact_mod_cast h'
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using h''
  have hne0 : (fun _ : ι => (1 : ℝ)) ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun h i
    simp at this
  have h1 := perronRoot_unique M hM _ _ (fun _ => zero_le_one) hne0 heig
  linarith

end General

/-- A word with only forward letters is reduced. -/
lemma isReduced_of_forall_snd {α : Type*} {l : List (α × Bool)}
    (h : ∀ a ∈ l, a.2 = true) : FreeGroup.IsReduced l := by
  rw [FreeGroup.isReduced_iff_not_step]
  intro L₂ hs
  cases hs with
  | not =>
    rename_i P Q x b
    have h1 := h (x, b) (by simp)
    have h2 := h (x, !b) (by simp)
    cases b <;> simp at h1 h2

/-! ## Graphs and edge paths -/

/-- A finite graph. Each geometric edge is stored once, with a chosen orientation.
Loops and multiple edges are allowed. -/
structure Graph where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  src : E → V
  tgt : E → V

attribute [instance] Graph.fintypeV Graph.decEqV Graph.fintypeE Graph.decEqE

namespace Graph

variable (G : Graph)

/-- An oriented edge: `(e, true)` crosses `e` forwards, `(e, false)` backwards. -/
abbrev Letter := G.E × Bool

/-- Initial vertex of an oriented edge. -/
def start (a : G.Letter) : G.V := if a.2 then G.src a.1 else G.tgt a.1

/-- Terminal vertex of an oriented edge. -/
def finish (a : G.Letter) : G.V := if a.2 then G.tgt a.1 else G.src a.1

/-- `G.IsPath u w l`: the list of oriented edges `l` is an edge path from `u` to `w`. -/
def IsPath : G.V → G.V → List G.Letter → Prop
  | u, w, [] => u = w
  | u, w, a :: l => G.start a = u ∧ IsPath (G.finish a) w l

variable {G}

@[simp] lemma isPath_nil {u w : G.V} : G.IsPath u w [] ↔ u = w := Iff.rfl

@[simp] lemma isPath_cons {u w : G.V} {a : G.Letter} {l : List G.Letter} :
    G.IsPath u w (a :: l) ↔ G.start a = u ∧ G.IsPath (G.finish a) w l := Iff.rfl

lemma isPath_append {u w : G.V} {l₁ l₂ : List G.Letter} :
    G.IsPath u w (l₁ ++ l₂) ↔ ∃ x, G.IsPath u x l₁ ∧ G.IsPath x w l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, isPath_cons, ih]
    constructor
    · rintro ⟨h, x, h1, h2⟩; exact ⟨x, ⟨h, h1⟩, h2⟩
    · rintro ⟨x, ⟨h, h1⟩, h2⟩; exact ⟨h, x, h1, h2⟩

lemma finish_flip (x : G.E) (b : Bool) : G.finish (x, !b) = G.start (x, b) := by
  cases b <;> rfl

lemma start_flip (x : G.E) (b : Bool) : G.start (x, !b) = G.finish (x, b) := by
  cases b <;> rfl

lemma invRev_cons (a : G.Letter) (l : List G.Letter) :
    FreeGroup.invRev (a :: l) = FreeGroup.invRev l ++ [(a.1, !a.2)] := by
  simp [FreeGroup.invRev]

/-- Reversing a path. -/
lemma isPath_invRev {u w : G.V} {l : List G.Letter} (h : G.IsPath u w l) :
    G.IsPath w u (FreeGroup.invRev l) := by
  induction l generalizing u with
  | nil => simp only [isPath_nil] at h; subst h; simp [FreeGroup.invRev]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h
    rw [invRev_cons]
    refine isPath_append.mpr ⟨G.finish a, ih h2, ?_⟩
    rcases a with ⟨x, b⟩
    simp only [isPath_cons, isPath_nil, start_flip, finish_flip]
    exact ⟨trivial, h1⟩

/-- Cancelling a backtrack `x x⁻¹` keeps a path a path with the same endpoints. -/
lemma isPath_of_step {u w : G.V} {L₁ L₂ : List G.Letter}
    (hs : FreeGroup.Red.Step L₁ L₂) (h : G.IsPath u w L₁) : G.IsPath u w L₂ := by
  cases hs with
  | not =>
    rename_i P Q x b
    obtain ⟨y, hP, hrest⟩ := isPath_append.mp h
    refine isPath_append.mpr ⟨y, hP, ?_⟩
    rw [isPath_cons, isPath_cons] at hrest
    obtain ⟨hs1, -, hQ⟩ := hrest
    rwa [finish_flip, hs1] at hQ

lemma isPath_of_red {u w : G.V} {L₁ L₂ : List G.Letter}
    (hr : FreeGroup.Red L₁ L₂) (h : G.IsPath u w L₁) : G.IsPath u w L₂ := by
  have hr' : Relation.ReflTransGen FreeGroup.Red.Step L₁ L₂ := hr
  clear hr
  induction hr' with
  | refl => exact h
  | tail _ hs ih => exact isPath_of_step hs ih

/-- Reducing (tightening) a path keeps its endpoints. -/
lemma isPath_reduce {u w : G.V} {l : List G.Letter} (h : G.IsPath u w l) :
    G.IsPath u w (FreeGroup.reduce l) :=
  isPath_of_red FreeGroup.reduce.red h

/-! ### Chains, boundary and cycles -/

variable (G)

/-- The signed edge count (simplicial 1-chain) of a word. -/
def signedVec (l : List G.Letter) : G.E → ℤ :=
  (l.map fun a => if a.2 then Pi.single a.1 1 else -Pi.single a.1 1).sum

/-- Boundary map `C₁(G; ℤ) → C₀(G; ℤ)`, `e ↦ tgt e - src e`. -/
def boundary (c : G.E → ℤ) : G.V → ℤ :=
  fun v => ∑ e, c e * ((if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0))

/-- The cycle space `Z₁(G; ℤ) = H₁(G; ℤ)`. -/
def cycles : Set (G.E → ℤ) := {c | G.boundary c = 0}

variable {G}

@[simp] lemma signedVec_nil : G.signedVec [] = 0 := by simp [signedVec]

lemma signedVec_cons (a : G.Letter) (l : List G.Letter) :
    G.signedVec (a :: l) =
      (if a.2 then Pi.single a.1 1 else -Pi.single a.1 1) + G.signedVec l := by
  simp only [signedVec, List.map_cons, List.sum_cons]

lemma signedVec_append (l₁ l₂ : List G.Letter) :
    G.signedVec (l₁ ++ l₂) = G.signedVec l₁ + G.signedVec l₂ := by
  simp [signedVec, List.map_append, List.sum_append]

lemma signedVec_invRev (l : List G.Letter) :
    G.signedVec (FreeGroup.invRev l) = -G.signedVec l := by
  induction l with
  | nil => simp [FreeGroup.invRev]
  | cons a l ih =>
    rw [invRev_cons, signedVec_append, ih, signedVec_cons, signedVec_cons]
    rcases a with ⟨x, b⟩
    cases b <;> simp

/-- Per entry, the signed count is bounded by the unsigned count and has the same parity. -/
lemma signedVec_bound (l : List G.Letter) (e' : G.E) :
    |G.signedVec l e'| ≤ (l.countP (fun a => a.1 = e') : ℤ) ∧
      Even ((l.countP (fun a => a.1 = e') : ℤ) - |G.signedVec l e'|) := by
  have key : ∀ l : List G.Letter,
      -(l.countP (fun a => a.1 = e') : ℤ) ≤ G.signedVec l e' ∧
      G.signedVec l e' ≤ (l.countP (fun a => a.1 = e') : ℤ) ∧
      ((l.countP (fun a => a.1 = e') : ℤ) - G.signedVec l e') % 2 = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rcases a with ⟨x, b⟩
      rw [signedVec_cons, List.countP_cons]
      by_cases hx : x = e'
      · subst hx
        cases b <;> simp <;> omega
      · cases b <;> simp [hx] <;> omega
  obtain ⟨h1, h2, h3⟩ := key l
  refine ⟨abs_le.mpr ⟨h1, h2⟩, ?_⟩
  rw [Int.even_iff]
  rcases abs_choice (G.signedVec l e') with h | h <;> rw [h] <;> omega

lemma boundary_add (c d : G.E → ℤ) : G.boundary (c + d) = G.boundary c + G.boundary d := by
  ext v; simp [boundary, add_mul, Finset.sum_add_distrib]

lemma boundary_neg (c : G.E → ℤ) : G.boundary (-c) = -G.boundary c := by
  ext v; simp [boundary, neg_mul, Finset.sum_neg_distrib]

@[simp] lemma boundary_zero : G.boundary 0 = 0 := by ext v; simp [boundary]

lemma boundary_single (x : G.E) :
    G.boundary (Pi.single x 1) = Pi.single (G.tgt x) 1 - Pi.single (G.src x) 1 := by
  ext v
  by_cases h1 : G.tgt x = v <;> by_cases h2 : G.src x = v
  · simp [boundary, Pi.single_apply, h1, h2]
  · simp [boundary, Pi.single_apply, h1, h2, Ne.symm h2]
  · simp [boundary, Pi.single_apply, h1, h2, Ne.symm h1]
  · simp [boundary, Pi.single_apply, h1, h2, Ne.symm h1, Ne.symm h2]

/-- The chain of a path from `u` to `w` has boundary `w - u`. -/
lemma boundary_signedVec {u w : G.V} {l : List G.Letter} (h : G.IsPath u w l) :
    G.boundary (G.signedVec l) = Pi.single w 1 - Pi.single u 1 := by
  induction l generalizing u with
  | nil => simp only [isPath_nil] at h; subst h; simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h
    subst h1
    rw [signedVec_cons, boundary_add, ih h2]
    rcases a with ⟨x, b⟩
    cases b <;> simp [boundary_neg, boundary_single, start, finish]

/-- Abelianization `F(E) → ℤ^E` (exponent sums), as a monoid hom. -/
def chainHom (G : Graph) : FreeGroup G.E →* Multiplicative (G.E → ℤ) :=
  FreeGroup.lift fun e => Multiplicative.ofAdd (Pi.single e 1)

lemma mk_cons_eq {α : Type*} (a : α × Bool) (l : List (α × Bool)) :
    FreeGroup.mk (a :: l) = FreeGroup.mk [a] * FreeGroup.mk l := by
  rw [FreeGroup.mul_mk]; rfl

lemma chainHom_mk (l : List G.Letter) :
    Multiplicative.toAdd (G.chainHom (FreeGroup.mk l)) = G.signedVec l := by
  induction l with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a l ih =>
    rw [mk_cons_eq, map_mul, toAdd_mul, ih, signedVec_cons]
    congr 1
    rcases a with ⟨x, b⟩
    cases b <;> simp [chainHom, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of]

lemma chainHom_surjective : Function.Surjective G.chainHom := by
  intro c
  have hc : c = ∏ e, (Multiplicative.ofAdd (Pi.single e (1 : ℤ))) ^ (Multiplicative.toAdd c e) := by
    apply Multiplicative.toAdd.injective
    funext j
    simp [toAdd_prod, Finset.sum_apply, Pi.single_apply]
  rw [← MonoidHom.mem_range, hc]
  exact Subgroup.prod_mem _ fun e _ =>
    Subgroup.zpow_mem _ (MonoidHom.mem_range.mpr ⟨FreeGroup.of e, by simp [chainHom]⟩) _

/-- Free reduction does not change the 1-chain. -/
lemma signedVec_reduce (l : List G.Letter) :
    G.signedVec (FreeGroup.reduce l) = G.signedVec l := by
  rw [← chainHom_mk, FreeGroup.reduce.self, chainHom_mk]

/-! ### Connectivity and generators of the cycle space -/

variable (G) in
/-- Vertices are equivalent when an edge path joins them (the connected components of `G`). -/
def reachSetoid : Setoid G.V where
  r u w := ∃ l, G.IsPath u w l
  iseqv :=
    { refl := fun _ => ⟨[], rfl⟩
      symm := fun ⟨_, h⟩ => ⟨_, isPath_invRev h⟩
      trans := fun ⟨_, h₁⟩ ⟨_, h₂⟩ => ⟨_, isPath_append.mpr ⟨_, h₁, h₂⟩⟩ }

/-- The cycle space is spanned by chains of closed paths: any additive subgroup containing all
of those contains every cycle. -/
lemma mem_of_mem_cycles (H : AddSubgroup (G.E → ℤ))
    (hH : ∀ v l, G.IsPath v v l → G.signedVec l ∈ H) {c : G.E → ℤ} (hc : c ∈ G.cycles) :
    c ∈ H := by
  -- choose a root in each component and a path `γ v` from the root of `v` to `v`
  let root : G.V → G.V := fun v => (Quotient.mk G.reachSetoid v).out
  have hroot : ∀ v, ∃ l, G.IsPath (root v) v l := fun v =>
    Quotient.mk_out (s := G.reachSetoid) v
  choose γ hγ using hroot
  -- go from the root to `src e`, cross `e`, and return from `tgt e`
  have hloop : ∀ e, G.signedVec (γ (G.src e)) + Pi.single e 1 - G.signedVec (γ (G.tgt e)) ∈ H := by
    intro e
    have hr : root (G.tgt e) = root (G.src e) :=
      congrArg Quotient.out (Quotient.sound (s := G.reachSetoid)
        (show ∃ l, G.IsPath (G.tgt e) (G.src e) l from
          ⟨[(e, false)], by simp [start, finish]⟩))
    have hp : G.IsPath (root (G.src e)) (root (G.src e))
        (γ (G.src e) ++ (e, true) :: FreeGroup.invRev (γ (G.tgt e))) := by
      refine isPath_append.mpr ⟨_, hγ _, rfl, ?_⟩
      rw [← hr]
      exact isPath_invRev (hγ _)
    have := hH _ _ hp
    rwa [signedVec_append, signedVec_cons, signedVec_invRev, ite_eq_left rfl, ← add_assoc,
      ← sub_eq_add_neg] at this
  -- since `c` is a cycle, the contributions of the paths `γ v` cancel
  have htree : ∑ e, c e • (G.signedVec (γ (G.src e)) - G.signedVec (γ (G.tgt e))) = 0 := by
    have hv : ∀ v, ∑ e, c e * ((if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0))
        = 0 := fun v => congrFun hc v
    have := Finset.sum_eq_zero (s := Finset.univ)
      (f := fun v => (∑ e, c e * ((if G.tgt e = v then 1 else 0) -
        (if G.src e = v then 1 else 0))) • G.signedVec (γ v)) (fun v _ => by rw [hv, zero_smul])
    simp only [Finset.sum_smul] at this
    rw [Finset.sum_comm] at this
    rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sub_smul, ite_smul, zero_smul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_sub, neg_sub]
  have hsum : ∑ e, c e • (G.signedVec (γ (G.src e)) + Pi.single e 1 -
      G.signedVec (γ (G.tgt e))) = c := by
    simp only [add_sub_right_comm, smul_add, Finset.sum_add_distrib, htree, zero_add]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hsum]
  exact sum_mem fun e _ => zsmul_mem (hloop e) _

end Graph

/-! ## Graph maps -/

/-- A combinatorial self-map of `G`: vertices go to vertices and each edge goes to a nonempty
reduced edge path between the images of its endpoints. -/
structure GraphMap (G : Graph) where
  vmap : G.V → G.V
  emap : G.E → List G.Letter
  isPath : ∀ e, G.IsPath (vmap (G.src e)) (vmap (G.tgt e)) (emap e)
  ne_nil : ∀ e, emap e ≠ []
  isReduced : ∀ e, FreeGroup.IsReduced (emap e)

namespace GraphMap

variable {G : Graph} (f : GraphMap G)

/-- Image of an oriented edge. -/
def letterImage (a : G.Letter) : List G.Letter :=
  if a.2 then f.emap a.1 else FreeGroup.invRev (f.emap a.1)

/-- Image of an edge path (concatenated, *not* reduced). -/
def mapPath (l : List G.Letter) : List G.Letter := l.flatMap f.letterImage

/-- `f^k(e)` as an unreduced concatenation of edge images. -/
def iterate (k : ℕ) (e : G.E) : List G.Letter := f.mapPath^[k] [(e, true)]

/-- Transition matrix: `M e e'` = number of times `f(e)` crosses `e'`. -/
def transitionMatrix : Matrix G.E G.E ℕ := fun e e' => (f.emap e).countP (fun a => a.1 = e')

/-- Signed transition matrix: row `e` is the 1-chain of `f(e)`. -/
def signedMatrix : Matrix G.E G.E ℤ := fun e => G.signedVec (f.emap e)

/-- Train track: no iterate of an edge ever backtracks. -/
def IsTrainTrack : Prop := ∀ k e, FreeGroup.IsReduced (f.iterate k e)

/-- Homotopy equivalence, stated combinatorially: on reduced edge paths (= morphisms of the
fundamental groupoid), `p ↦ reduce (f p)` is a bijection between paths `u → w` and paths
`f u → f w`, for all vertices `u, w`. That is, `f` induces a fully faithful functor on the
fundamental groupoid, which for a self-map of a finite graph is equivalent to `f` being a
homotopy equivalence. -/
def IsHomotopyEquiv : Prop :=
  ∀ u w : G.V, Set.BijOn (fun l => FreeGroup.reduce (f.mapPath l))
    {l | G.IsPath u w l ∧ FreeGroup.IsReduced l}
    {l | G.IsPath (f.vmap u) (f.vmap w) l ∧ FreeGroup.IsReduced l}

/-- Irreducible expanding train track homotopy equivalences. -/
structure IsIrreducibleTrainTrack [Nonempty G.E] : Prop where
  homotopyEquiv : f.IsHomotopyEquiv
  trainTrack : f.IsTrainTrack
  irreducible : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible
  expanding : 1 < perronRoot f.transitionMatrix irreducible

/-- The stretch factor (Perron root of the transition matrix). -/
noncomputable def stretchFactor [Nonempty G.E] (hf : f.IsIrreducibleTrainTrack) : ℝ :=
  perronRoot f.transitionMatrix hf.irreducible

lemma mapPath_nil : f.mapPath [] = [] := rfl

lemma mapPath_cons (a : G.Letter) (l : List G.Letter) :
    f.mapPath (a :: l) = f.letterImage a ++ f.mapPath l := by
  simp [mapPath]

lemma iterate_succ (k : ℕ) (e : G.E) : f.iterate (k + 1) e = f.mapPath (f.iterate k e) := by
  simp only [iterate, Function.iterate_succ_apply']

lemma isPath_letterImage (a : G.Letter) :
    G.IsPath (f.vmap (G.start a)) (f.vmap (G.finish a)) (f.letterImage a) := by
  rcases a with ⟨e, b⟩
  cases b
  · simpa [letterImage, Graph.start, Graph.finish] using Graph.isPath_invRev (f.isPath e)
  · simpa [letterImage, Graph.start, Graph.finish] using f.isPath e

lemma isPath_mapPath {u w : G.V} {l : List G.Letter} (h : G.IsPath u w l) :
    G.IsPath (f.vmap u) (f.vmap w) (f.mapPath l) := by
  induction l generalizing u with
  | nil => simp only [Graph.isPath_nil] at h; subst h; simp [mapPath]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h
    subst h1
    rw [mapPath_cons]
    exact Graph.isPath_append.mpr ⟨_, f.isPath_letterImage a, ih h2⟩

/-- The 1-chain of `f(l)` is the 1-chain of `l` times the signed matrix. -/
lemma signedVec_mapPath (l : List G.Letter) :
    G.signedVec (f.mapPath l) = G.signedVec l ᵥ* f.signedMatrix := by
  induction l with
  | nil => simp [mapPath]
  | cons a l ih =>
    rw [mapPath_cons, Graph.signedVec_append, ih, Graph.signedVec_cons, add_vecMul]
    congr 1
    rcases a with ⟨x, b⟩
    cases b
    · simp [letterImage, Graph.signedVec_invRev, neg_vecMul]; rfl
    · simp [letterImage]; rfl

/-! ### Positive maps are train track maps -/

lemma mapPath_positive (hf : ∀ e, ∀ a ∈ f.emap e, a.2 = true) {l : List G.Letter}
    (hl : ∀ a ∈ l, a.2 = true) : ∀ a ∈ f.mapPath l, a.2 = true := by
  intro a ha
  simp only [mapPath, List.mem_flatMap] at ha
  obtain ⟨b, hb, hab⟩ := ha
  rw [letterImage, ite_eq_left (hl b hb)] at hab
  exact hf b.1 a hab

/-- If every edge image crosses edges only forwards, `f` is a train track map. -/
lemma isTrainTrack_of_positive (hf : ∀ e, ∀ a ∈ f.emap e, a.2 = true) : f.IsTrainTrack := by
  have hpos : ∀ k e, ∀ a ∈ f.iterate k e, a.2 = true := by
    intro k e
    induction k with
    | zero =>
      intro a ha
      simp only [iterate, Function.iterate_zero, id, List.mem_singleton] at ha
      subst ha; rfl
    | succ k ih => rw [iterate_succ]; exact f.mapPath_positive hf ih
  exact fun k e => isReduced_of_forall_snd (hpos k e)

end GraphMap

/-! ## Valid transition matrices (the matrix-level relaxation) -/

/-- Necessary conditions on the transition matrix of an irreducible expanding homotopy
equivalence of `G`, phrased without the map. Generalizes `IsValidRoseTransition`:
`A` is the induced chain map on `C₁(G; ℤ)`, it must commute with the boundary (for some vertex
map `φ`) and restrict to an automorphism of the cycle space `H₁(G; ℤ)`.

These are necessary conditions only: a matrix satisfying them need not be the transition matrix of
a train track map. -/
structure IsValidTransition (G : Graph) [Nonempty G.E] (M : Matrix G.E G.E ℕ) : Prop where
  irreducible : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible
  expanding : 1 < perronRoot M irreducible
  abelianization : ∃ (φ : G.V → G.V) (A : Matrix G.E G.E ℤ),
    (∀ e e', |A e e'| ≤ (M e e' : ℤ) ∧ Even ((M e e' : ℤ) - |A e e'|)) ∧
    (∀ e, G.boundary (A e) = Pi.single (φ (G.tgt e)) 1 - Pi.single (φ (G.src e)) 1) ∧
    Set.BijOn (fun c => c ᵥ* A) G.cycles G.cycles

lemma IsValidTransition.card_succ_le {G : Graph} [Nonempty G.E] {M : Matrix G.E G.E ℕ}
    (hM : IsValidTransition G M) : Fintype.card G.E + 1 ≤ matrixEntrySum M :=
  card_succ_le_entrySum M hM.irreducible hM.expanding

namespace GraphMap

variable {G : Graph} (f : GraphMap G)

/-- A graph map sends cycles to cycles. -/
lemma cycles_mapsTo :
    Set.MapsTo (fun c => c ᵥ* f.signedMatrix) G.cycles G.cycles := by
  intro c hc
  -- `D` is the boundary matrix and `P` the matrix of the vertex map
  let D : Matrix G.E G.V ℤ := Matrix.of fun e v =>
    (if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0)
  let P : Matrix G.V G.V ℤ := Matrix.of fun x v => if f.vmap x = v then 1 else 0
  have hchain : f.signedMatrix * D = D * P := by
    ext e v
    have h := congrFun (G.boundary_signedVec (f.isPath e)) v
    refine h.trans ?_
    simp only [D, P, Matrix.mul_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [Pi.single_apply, eq_comm]
  have hc' : c ᵥ* D = 0 := hc
  show (c ᵥ* f.signedMatrix) ᵥ* D = 0
  rw [vecMul_vecMul, hchain, ← vecMul_vecMul, hc', zero_vecMul]

/-- A homotopy equivalence meets every connected component: it is injective on components,
hence surjective since there are finitely many. -/
lemma exists_path_vmap (hf : f.IsHomotopyEquiv) (x : G.V) :
    ∃ u l, G.IsPath (f.vmap u) x l := by
  let g : Quotient G.reachSetoid → Quotient G.reachSetoid :=
    Quotient.map f.vmap fun _ _ ⟨_, h⟩ => ⟨_, f.isPath_mapPath h⟩
  have hinj : Function.Injective g := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h u w =>
      intro h
      obtain ⟨l, hl⟩ := Quotient.exact h
      obtain ⟨p, hp, -⟩ :=
        (hf u w).surjOn ⟨Graph.isPath_reduce hl, (FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem)⟩
      exact Quotient.sound (s := G.reachSetoid) ⟨p, hp.1⟩
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj (Quotient.mk _ x)
  induction a using Quotient.inductionOn with
  | h u => exact ⟨u, Quotient.exact ha⟩

/-- A homotopy equivalence is surjective on cycles. -/
lemma cycles_surjOn (hf : f.IsHomotopyEquiv) :
    Set.SurjOn (fun c => c ᵥ* f.signedMatrix) G.cycles G.cycles := by
  intro d hd
  -- the image of the cycle space, as a subgroup
  let Z : AddSubgroup (G.E → ℤ) :=
    { carrier := G.cycles
      zero_mem' := G.boundary_zero
      add_mem' := fun {a b} (ha : G.boundary a = 0) (hb : G.boundary b = 0) =>
        show G.boundary (a + b) = 0 by rw [Graph.boundary_add, ha, hb, add_zero]
      neg_mem' := fun {a} (ha : G.boundary a = 0) =>
        show G.boundary (-a) = 0 by rw [Graph.boundary_neg, ha, neg_zero] }
  let H : AddSubgroup (G.E → ℤ) :=
    Z.map (Matrix.vecMulLinear f.signedMatrix).toAddMonoidHom
  show d ∈ H
  refine Graph.mem_of_mem_cycles H (fun x l hl => ?_) hd
  -- move the closed path `l` to a basepoint of the form `f u`
  obtain ⟨u, γ, hγ⟩ := f.exists_path_vmap hf x
  have hq : G.IsPath (f.vmap u) (f.vmap u) (γ ++ l ++ FreeGroup.invRev γ) :=
    Graph.isPath_append.mpr
      ⟨x, Graph.isPath_append.mpr ⟨x, hγ, hl⟩, Graph.isPath_invRev hγ⟩
  obtain ⟨p, hp, hpq⟩ :=
    (hf u u).surjOn ⟨Graph.isPath_reduce hq, (FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem)⟩
  refine ⟨G.signedVec p, ?_, ?_⟩
  · show G.boundary (G.signedVec p) = 0
    rw [Graph.boundary_signedVec hp.1, sub_self]
  · show G.signedVec p ᵥ* f.signedMatrix = G.signedVec l
    have h := congrArg G.signedVec hpq
    simp only [Graph.signedVec_reduce, signedVec_mapPath, Graph.signedVec_append,
      Graph.signedVec_invRev] at h
    rw [h, add_neg_cancel_comm]

/-- A homotopy equivalence induces an automorphism of `H₁(G; ℤ) = Z₁(G; ℤ)`.

Surjectivity comes from lifting closed paths along `f`. Injectivity is then automatic, because
a surjective endomorphism of a finitely generated `ℤ`-module is injective. -/
theorem cycles_bijOn (hf : f.IsHomotopyEquiv) :
    Set.BijOn (fun c => c ᵥ* f.signedMatrix) G.cycles G.cycles := by
  refine ⟨f.cycles_mapsTo, ?_, f.cycles_surjOn hf⟩
  let Z : Submodule ℤ (G.E → ℤ) :=
    { carrier := G.cycles
      zero_mem' := G.boundary_zero
      add_mem' := fun {a b} (ha : G.boundary a = 0) (hb : G.boundary b = 0) =>
        show G.boundary (a + b) = 0 by rw [Graph.boundary_add, ha, hb, add_zero]
      smul_mem' := fun n a (ha : G.boundary a = 0) => by
        show G.boundary (n • a) = 0
        ext v
        have hv : ∑ e, a e * ((if G.tgt e = v then 1 else 0) - (if G.src e = v then 1 else 0))
            = 0 := congrFun ha v
        simp only [Graph.boundary, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          hv, mul_zero, Pi.zero_apply] }
  let g : Z →ₗ[ℤ] Z := (Matrix.vecMulLinear f.signedMatrix).restrict f.cycles_mapsTo
  have hg : Function.Surjective g := by
    rintro ⟨d, hd⟩
    obtain ⟨c, hc, h⟩ := f.cycles_surjOn hf hd
    exact ⟨⟨c, hc⟩, Subtype.ext h⟩
  intro a ha b hb h
  have hinj := IsNoetherian.injective_of_surjective_endomorphism g hg
  exact congrArg Subtype.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.ext h))

/-- An honest irreducible expanding homotopy equivalence has a valid transition matrix.
(Uses `cycles_bijOn`.) -/
theorem isValidTransition_of_homotopyEquiv [Nonempty G.E] (hf : f.IsHomotopyEquiv)
    (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (hexp : 1 < perronRoot f.transitionMatrix hirr) :
    IsValidTransition G f.transitionMatrix where
  irreducible := hirr
  expanding := hexp
  abelianization := ⟨f.vmap, f.signedMatrix, fun e e' => G.signedVec_bound (f.emap e) e',
    fun e => G.boundary_signedVec (f.isPath e), f.cycles_bijOn hf⟩

end GraphMap

end TrainTrack
