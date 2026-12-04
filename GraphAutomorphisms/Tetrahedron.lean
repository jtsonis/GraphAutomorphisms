import PerronFrobenius
import HamSongLemma
import Irreducible
import TrainTrack
import MidasConjecture
import RootsAndPolynomials
import OnionTheorem

open Matrix

/-!
# The tetrahedron `K₄` and the Midas Conjecture

**STATUS: compiles against Mathlib with no `sorry`** (axioms: `propext`, `Classical.choice`,
`Quot.sound`).  The graph-map/free-group bridge (`GraphMap.freeHom`, `GraphMap.mk_mapPath`,
`GraphMap.isHomotopyEquiv_of_inverse`) is imported from `OnionTheorem.lean`.

## The graph

`K₄` has vertices `v0 … v3` and six edges
`e0 : v0 → v1`, `e1 : v1 → v2`, `e2 : v2 → v0`, `e3 : v3 → v0`, `e4 : v3 → v1`, `e5 : v3 → v2`.
Its fundamental group is the free group `F₃`.

## The candidate `B`

On vertices `v0 ↦ v1 ↦ v2 ↦ v0`, `v3 ↦ v3`, and on edges

    e0 ↦ e1        e1 ↦ e2        e2 ↦ ē3 e4
    e3 ↦ e4        e4 ↦ e5        e5 ↦ e4 ē0

The transition matrix has entry sum `8` and characteristic polynomial `(x³ − x − 1)(x³ + 1)`, so
the stretch factor is the plastic number `≈ 1.3247`, the same as the minimum for the 3-rose.

## What is proved here

* `tetMap_irreducibleTrainTrack`: `B` is a homotopy equivalence (explicit inverse `tetMapInv`),
  a train track map (turns closed under `Df`), irreducible (the transition digraph has the
  Hamiltonian cycle `e0 → e1 → ⋯ → e5 → e0`) and expanding.
* `tetMap_stretchFactor`: its stretch factor is `plastic` (eigenvector `(λ²−1, 1, λ, λ²−1, 1, λ)`).
* `tetMap_entrySum`: its entry sum is `8`.
* `tet_seven_le_entrySum`: every irreducible expanding train track map of `K₄` has entry sum `≥ 7`
  (generic lemma `card_succ_le_entrySum`).
* `tet_stretch_ge_of_eleven_le`: every one with entry sum `≥ 11` stretches by at least `plastic`
  (Ham–Song: `ρ⁶ ≥ 11 − 5 = 6 > plastic⁶`).
* `tetFiniteRange`: the remaining finite range, by a machine-checked exhaustive search (below).
* `midas_tet`: **the Midas Conjecture for `K₄`**, with no hypotheses.

## The finite range (`tetFiniteRange`)

Two finite facts are needed between the generic bounds (entry sum `≥ 7`, and Ham–Song for entry
sum `≥ 11`); both are proved by a kernel-checked enumeration (`decide +kernel`, no
`native_decide`):

1. **No irreducible map of `K₄` has entry sum `7`.**
2. **Every irreducible train track map with entry sum `8, 9` or `10` stretches by at least
   `plastic`.**

Each edge `e` goes to a reduced path of length `1 … 5` from `φ(src e)` to `φ(tgt e)`; these
paths are listed in `pathTable`, whose completeness is checked against a naive enumeration
(`ptab_complete`).  For each of the `256` vertex maps `φ`, `checkPhi φ` runs over all `103 368`
edge assignments with entry sum `≤ 10` and certifies, for each, one of

* some edge is crossed by no edge image (`coverB`), or a closed proper edge set exists
  (`notIrrB`): the transition matrix is reducible;
* the Perron root is `≥ plastic`, by a Collatz–Wielandt vector (`le_perronRoot_of_le_mulVec`):
  either an integer vector `v = (1 + M)⁶ 1` with `M v ≥ 1.3248 v` (`certR`; `1.3248 > plastic`),
  or a vector with entries in `{1, ρ, ρ²}`, `ρ = plastic`, with `M v ≥ ρ v` coefficientwise in
  `ℕ[ρ]` (`certP`, using `ρ³ = ρ + 1`);
* some iterate `f^k(e)`, `k ≤ 4`, backtracks (`notTTB`): not a train track.

Only the soundness of each certificate is proved; the search itself is just computation.
The homotopy-equivalence hypothesis is never needed for this range.
-/

namespace TrainTrack

/-! ## Decidability of paths (used only to check the data below by `decide`) -/

namespace Graph
variable (G : Graph)

instance decidableIsPath : (u w : G.V) → (l : List G.Letter) → Decidable (G.IsPath u w l)
  | u, w, [] => inferInstanceAs (Decidable (u = w))
  | u, w, a :: l =>
    haveI := decidableIsPath (G.finish a) w l
    inferInstanceAs (Decidable (G.start a = u ∧ G.IsPath (G.finish a) w l))

end Graph

/-! ## The tetrahedron -/

def tetSrc : Fin 6 → Fin 4 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 3
def tetTgt : Fin 6 → Fin 4 | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2

/-- The tetrahedron `K₄`: four vertices, six edges. -/
abbrev tet : Graph where
  V := Fin 4
  E := Fin 6
  src := tetSrc
  tgt := tetTgt

instance : Nonempty tet.E := ⟨(0 : Fin 6)⟩

/-! ## The candidate map and its inverse -/

def tetVmap : Fin 4 → Fin 4 | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3

def tetEmap : Fin 6 → List (Fin 6 × Bool)
  | 0 => [(1, true)]
  | 1 => [(2, true)]
  | 2 => [(3, false), (4, true)]
  | 3 => [(4, true)]
  | 4 => [(5, true)]
  | 5 => [(4, true), (0, false)]

def tetVmapInv : Fin 4 → Fin 4 | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3

def tetEmapInv : Fin 6 → List (Fin 6 × Bool)
  | 0 => [(5, false), (3, true)]
  | 1 => [(0, true)]
  | 2 => [(1, true)]
  | 3 => [(3, true), (2, false)]
  | 4 => [(3, true)]
  | 5 => [(4, true)]

/-- A list of letters is "reduced" if consecutive letters are not mutually inverse; checked by
`decide`. -/
def redRel (a b : Fin 6 × Bool) : Bool := decide (a.1 = b.1 → a.2 = b.2)

/-- Boolean version of `List.IsChain`, so that chains can be checked by `decide`. -/
def chainB {α : Type} (R : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => R a b && chainB R (b :: l)

lemma isChain_of_chainB {α : Type} (R : α → α → Bool) :
    ∀ l : List α, chainB R l = true → l.IsChain (fun a b => R a b = true)
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton a
  | a :: b :: l, h => by
    simp only [chainB, Bool.and_eq_true] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, isChain_of_chainB R (b :: l) h.2⟩

lemma isReduced_of_chainB (l : List (Fin 6 × Bool)) (h : chainB redRel l = true) :
    FreeGroup.IsReduced l :=
  (isChain_of_chainB redRel l h).imp fun _ _ hab => of_decide_eq_true hab

theorem tetEmap_path : ∀ e : Fin 6,
    tet.IsPath (tetVmap (tetSrc e)) (tetVmap (tetTgt e)) (tetEmap e) := by decide +kernel
theorem tetEmap_ne_nil : ∀ e : Fin 6, tetEmap e ≠ [] := by decide +kernel
theorem tetEmap_chain : ∀ e : Fin 6, chainB redRel (tetEmap e) = true := by decide +kernel

theorem tetEmapInv_path : ∀ e : Fin 6,
    tet.IsPath (tetVmapInv (tetSrc e)) (tetVmapInv (tetTgt e)) (tetEmapInv e) := by decide +kernel
theorem tetEmapInv_ne_nil : ∀ e : Fin 6, tetEmapInv e ≠ [] := by decide +kernel
theorem tetEmapInv_chain : ∀ e : Fin 6, chainB redRel (tetEmapInv e) = true := by decide +kernel

/-- The candidate train track map `B` of `K₄`. -/
def tetMap : GraphMap tet where
  vmap := tetVmap
  emap := tetEmap
  isPath := tetEmap_path
  ne_nil := tetEmap_ne_nil
  isReduced := fun e => isReduced_of_chainB _ (tetEmap_chain e)

/-- Its homotopy inverse. -/
def tetMapInv : GraphMap tet where
  vmap := tetVmapInv
  emap := tetEmapInv
  isPath := tetEmapInv_path
  ne_nil := tetEmapInv_ne_nil
  isReduced := fun e => isReduced_of_chainB _ (tetEmapInv_chain e)

/-! ## `tetMap` is a homotopy equivalence -/

theorem tet_inv_vmap : ∀ v : Fin 4, tetVmapInv (tetVmap v) = v := by decide

theorem tet_inv_gf : ∀ e : Fin 6,
    FreeGroup.reduce (tetMapInv.mapPath (tetMap.emap e)) = [(e, true)] := by decide +kernel

theorem tet_inv_fg : ∀ e : Fin 6,
    FreeGroup.reduce (tetMap.mapPath (tetMapInv.emap e)) = [(e, true)] := by decide +kernel

/-- If `g ∘ f` reduces edge `e` to itself then `g ∘ f` fixes the generator `e` of `π₁`. -/
lemma tet_comp_aux (f g : GraphMap tet) (e : tet.E)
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

lemma tet_left_inv (x : FreeGroup tet.E) : tetMapInv.freeHom (tetMap.freeHom x) = x := by
  have hcomp : tetMapInv.freeHom.comp tetMap.freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    exact tet_comp_aux tetMap tetMapInv e (tet_inv_gf e)
  have := DFunLike.congr_fun hcomp x
  simpa using this

lemma tet_right_inv (x : FreeGroup tet.E) : tetMap.freeHom (tetMapInv.freeHom x) = x := by
  have hcomp : tetMap.freeHom.comp tetMapInv.freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    exact tet_comp_aux tetMapInv tetMap e (tet_inv_fg e)
  have := DFunLike.congr_fun hcomp x
  simpa using this

theorem tetMap_isHomotopyEquiv : tetMap.IsHomotopyEquiv :=
  GraphMap.isHomotopyEquiv_of_inverse tetMap tetMapInv (fun v => tet_inv_vmap v)
    tet_left_inv tet_right_inv

/-! ## `tetMap` is a train track map

The legal turns `tetR` are closed under the derivative `Df` (last letter of the image of the first
letter, first letter of the image of the second), and contain no backtracking pair. -/

/-- The 16 turns taken by iterates of `tetMap` (as pairs of oriented edges). -/
def goodTurns : List ((Fin 6 × Bool) × (Fin 6 × Bool)) :=
  [((0,true),(4,false)), ((0,false),(2,false)), ((0,false),(3,false)), ((1,true),(5,false)),
   ((1,false),(4,false)), ((2,true),(0,true)), ((2,false),(5,false)), ((3,true),(0,true)),
   ((3,false),(4,true)), ((4,true),(0,false)), ((4,true),(1,true)), ((4,false),(3,true)),
   ((4,false),(5,true)), ((5,true),(1,false)), ((5,true),(2,true)), ((5,false),(4,true))]

def tetRb (x y : Fin 6 × Bool) : Bool := decide ((x, y) ∈ goodTurns)

abbrev tetR (x y : tet.Letter) : Prop := tetRb x y = true

/-- First and last letter of the image of an oriented edge. -/
def tetDF (a : tet.Letter) : tet.Letter := (tetMap.letterImage a).headD a
def tetDL (a : tet.Letter) : tet.Letter := (tetMap.letterImage a).getLastD a

theorem tetR_reduced : ∀ (e1 : Fin 6) (b1 : Bool) (e2 : Fin 6) (b2 : Bool),
    tetR (e1, b1) (e2, b2) → (e1 = e2 → b1 = b2) := by decide +kernel

theorem tetR_closed : ∀ (e1 : Fin 6) (b1 : Bool) (e2 : Fin 6) (b2 : Bool),
    tetR (e1, b1) (e2, b2) → tetR (tetDL (e1, b1)) (tetDF (e2, b2)) := by decide +kernel

theorem tet_head_letterImage : ∀ (e : Fin 6) (b : Bool),
    (tetMap.letterImage (e, b)).head? = some (tetDF (e, b)) := by decide +kernel

theorem tet_last_letterImage : ∀ (e : Fin 6) (b : Bool),
    (tetMap.letterImage (e, b)).getLast? = some (tetDL (e, b)) := by decide +kernel

theorem tet_letterImage_ne_nil : ∀ (e : Fin 6) (b : Bool), tetMap.letterImage (e, b) ≠ [] := by
  decide +kernel

theorem tet_letterImage_chain : ∀ (e : Fin 6) (b : Bool),
    chainB tetRb (tetMap.letterImage (e, b)) = true := by decide +kernel

lemma tet_letterImage (a : tet.Letter) :
    (tetMap.letterImage a).IsChain tetR ∧
      (∀ y ∈ (tetMap.letterImage a).head?, y = tetDF a) ∧
      (∀ y ∈ (tetMap.letterImage a).getLast?, y = tetDL a) ∧
      tetMap.letterImage a ≠ [] := by
  rcases a with ⟨e, b⟩
  refine ⟨isChain_of_chainB tetRb _ (tet_letterImage_chain e b), ?_, ?_,
    tet_letterImage_ne_nil e b⟩
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [tet_head_letterImage] at h
    exact (Option.some.inj h).symm
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [tet_last_letterImage] at h
    exact (Option.some.inj h).symm

lemma tet_mapPath_isChain :
    ∀ l : List tet.Letter, l.IsChain tetR → (tetMap.mapPath l).IsChain tetR
  | [], _ => by simp [GraphMap.mapPath_nil]
  | [a], _ => by
    rw [GraphMap.mapPath_cons, GraphMap.mapPath_nil, List.append_nil]
    exact (tet_letterImage a).1
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := tet_mapPath_isChain (b :: l) h.2
    rw [GraphMap.mapPath_cons]
    refine List.isChain_append.mpr ⟨(tet_letterImage a).1, ih, ?_⟩
    intro x hx y hy
    rw [GraphMap.mapPath_cons,
      List.head?_append_of_ne_nil _ (tet_letterImage b).2.2.2] at hy
    rw [(tet_letterImage a).2.2.1 x hx, (tet_letterImage b).2.1 y hy]
    exact tetR_closed a.1 a.2 b.1 b.2 h.1

theorem tetMap_isTrainTrack : tetMap.IsTrainTrack := by
  have hchain : ∀ k e, (tetMap.iterate k e).IsChain tetR := by
    intro k e
    induction k with
    | zero => exact List.isChain_singleton _
    | succ k ih =>
      rw [GraphMap.iterate_succ]
      exact tet_mapPath_isChain _ ih
  intro k e
  exact (hchain k e).imp fun a b h hab => tetR_reduced a.1 a.2 b.1 b.2 h hab

/-! ## The transition matrix: irreducible, entry sum `8`, Perron root `plastic` -/

/-- Row `e` counts how often `B(e)` crosses each edge. -/
def tetMatrix : Matrix (Fin 6) (Fin 6) ℕ :=
  !![0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 1, 0]

theorem tet_transition_entries (i j : Fin 6) :
    (tetEmap i).countP (fun a => a.1 = j) = tetMatrix i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma tetMap_transitionMatrix : tetMap.transitionMatrix = tetMatrix := by
  ext i j
  exact tet_transition_entries i j

theorem tetMatrix_entrySum : matrixEntrySum tetMatrix = 8 := by
  unfold matrixEntrySum
  decide +kernel

/-- **Entry sum of the candidate.** -/
theorem tetMap_entrySum : matrixEntrySum tetMap.transitionMatrix = 8 := by
  rw [tetMap_transitionMatrix]; exact tetMatrix_entrySum

/-- The transition digraph contains the Hamiltonian cycle `0 → 1 → 2 → 3 → 4 → 5 → 0`. -/
lemma tetMatrix_step (i : Fin 6) : 0 < tetMatrix i (i + 1) := by
  fin_cases i <;> decide

/-- Walking `k + 1` steps along the Hamiltonian cycle. -/
lemma tetMatrix_pow_pos (k : ℕ) (i : Fin 6) :
    0 < (tetMatrix ^ (k + 1)) i ((· + 1)^[k + 1] i) := by
  induction k with
  | zero => simpa using tetMatrix_step i
  | succ k ih =>
    have h1 : 0 < (tetMatrix ^ 1) ((· + 1)^[k + 1] i) ((· + 1)^[k + 1 + 1] i) := by
      rw [pow_one, Function.iterate_succ_apply' _ (k + 1)]
      exact tetMatrix_step _
    exact pos_pow_add tetMatrix ih h1

/-- Every vertex is reached from every other within one turn around the cycle. -/
lemma tet_cycle_reach : ∀ i j : Fin 6, ∃ k < 6, (· + 1)^[k + 1] i = j := by decide

lemma tetMatrix_irreducible : (tetMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  refine (isIrreducible_nat_iff _).mpr fun i j => ?_
  obtain ⟨k, -, hk⟩ := tet_cycle_reach i j
  exact ⟨k + 1, k.succ_pos, hk ▸ tetMatrix_pow_pos k i⟩

lemma tetMap_irreducible :
    (tetMap.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [tetMap_transitionMatrix]; exact tetMatrix_irreducible

/-- The plastic number `≈ 1.3247`: the real root of `x³ = x + 1` (the Perron root of the 3-rose). -/
noncomputable def plastic : ℝ := RoseRoots.rosePerronRoot 3 (by norm_num)

lemma plastic_spec : 1 < plastic ∧ plastic ^ 3 - plastic - 1 = 0 :=
  RoseRoots.rose_matrix_perron_root 3 (by norm_num)

lemma plastic_cubic : plastic ^ 3 = plastic + 1 := by linarith [plastic_spec.2]

/-- Perron eigenvector of `tetMatrix` (row convention `M v = λ v`). -/
noncomputable def tetVec : Fin 6 → ℝ :=
  ![plastic ^ 2 - 1, 1, plastic, plastic ^ 2 - 1, 1, plastic]

lemma tetVec_pos : ∀ i, 0 < tetVec i := by
  obtain ⟨h1, _⟩ := plastic_spec
  have hsq : 0 < plastic ^ 2 - 1 := by nlinarith
  have hp : 0 < plastic := by linarith
  intro i
  fin_cases i
  · exact hsq
  · exact one_pos
  · exact hp
  · exact hsq
  · exact one_pos
  · exact hp

lemma tetVec_ne_zero : tetVec ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [tetVec] at this

lemma tet_eigenvector :
    (tetMatrix.map (Nat.cast : ℕ → ℝ)) *ᵥ tetVec = plastic • tetVec := by
  have h3 := plastic_cubic
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, tetMatrix, tetVec] <;>
    linarith

lemma tetMatrix_perronRoot : perronRoot tetMatrix tetMatrix_irreducible = plastic :=
  (perronRoot_unique _ _ tetVec _ (fun i => (tetVec_pos i).le) tetVec_ne_zero
    tet_eigenvector).symm

lemma tetMap_perronRoot : perronRoot tetMap.transitionMatrix tetMap_irreducible = plastic := by
  rw [perronRoot_congr tetMap_transitionMatrix]
  exact tetMatrix_perronRoot

/-- **`B` is an irreducible expanding train track homotopy equivalence of `K₄`.** -/
theorem tetMap_irreducibleTrainTrack : tetMap.IsIrreducibleTrainTrack where
  homotopyEquiv := tetMap_isHomotopyEquiv
  trainTrack := tetMap_isTrainTrack
  irreducible := tetMap_irreducible
  expanding := by rw [tetMap_perronRoot]; exact plastic_spec.1

/-- Its stretch factor is the plastic number, the same as the minimum for the 3-rose. -/
theorem tetMap_stretchFactor :
    tetMap.stretchFactor tetMap_irreducibleTrainTrack = plastic := tetMap_perronRoot

theorem tetMap_stretchFactor_eq_rose :
    tetMap.stretchFactor tetMap_irreducibleTrainTrack = RoseRoots.rosePerronRoot 3 (by norm_num) :=
  tetMap_perronRoot

/-! ## Lower bounds that hold for every irreducible expanding train track map of `K₄` -/

lemma card_tet_E : Fintype.card tet.E = 6 := Fintype.card_fin 6

/-- Generic bound: an irreducible expanding `6 × 6` matrix has entry sum at least `7`. -/
theorem tet_seven_le_entrySum (g : GraphMap tet) (hg : g.IsIrreducibleTrainTrack) :
    7 ≤ matrixEntrySum g.transitionMatrix := by
  have h := card_succ_le_entrySum g.transitionMatrix hg.irreducible hg.expanding
  have hc := card_tet_E
  omega

lemma plastic_lt_seven_fifths : plastic < 7 / 5 := by
  obtain ⟨h1, h3⟩ := plastic_spec
  by_contra h
  push Not at h
  have hp : 0 ≤ plastic := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h) hp, mul_nonneg (sub_nonneg.2 h) (sq_nonneg plastic)]

lemma plastic_pow_six_lt : plastic ^ 6 < 6 := by
  have h := plastic_lt_seven_fifths
  obtain ⟨h1, _⟩ := plastic_spec
  have h6 : plastic ^ 6 = (plastic + 1) ^ 2 := by
    calc plastic ^ 6 = (plastic ^ 3) ^ 2 := by ring
      _ = (plastic + 1) ^ 2 := by rw [plastic_cubic]
  rw [h6]
  nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h1)]

/-- **Large entry sum forces a large stretch factor** (Ham–Song):
`ρ⁶ ≥ entrySum − 5 ≥ 6 > plastic⁶` as soon as `entrySum ≥ 11`. -/
theorem tet_stretch_ge_of_eleven_le (g : GraphMap tet) (hg : g.IsIrreducibleTrainTrack)
    (h : 11 ≤ matrixEntrySum g.transitionMatrix) : plastic ≤ g.stretchFactor hg := by
  have hHS := Ham_Song g.transitionMatrix hg.irreducible
  have hcard := card_tet_E
  rw [hcard] at hHS
  have hs : g.stretchFactor hg = perronRoot g.transitionMatrix hg.irreducible := rfl
  have hpos : 0 < perronRoot g.transitionMatrix hg.irreducible := by
    obtain ⟨_, _, hp, _⟩ := perronRoot_spec g.transitionMatrix hg.irreducible
    exact hp
  have h11 : (11 : ℝ) ≤ (matrixEntrySum g.transitionMatrix : ℝ) := by exact_mod_cast h
  have h6 : (6 : ℝ) ≤ perronRoot g.transitionMatrix hg.irreducible ^ 6 := by
    push_cast at hHS
    linarith
  rw [hs]
  by_contra hlt
  push Not at hlt
  have hlt6 : perronRoot g.transitionMatrix hg.irreducible ^ 6 < plastic ^ 6 := by
    exact pow_lt_pow_left₀ hlt hpos.le (by norm_num)
  linarith [plastic_pow_six_lt]

/-! ## The finite range: a machine-checked enumeration -/

/-- The two finite facts about `K₄` left open by the generic bounds above
(`tet_seven_le_entrySum`, `tet_stretch_ge_of_eleven_le`); proved below as `tetFiniteRange`. -/
structure TetFiniteRange : Prop where
  /-- No irreducible expanding train track map of `K₄` has entry sum exactly `7`. -/
  entrySum_ne_seven : ∀ (g : GraphMap tet), g.IsIrreducibleTrainTrack →
    matrixEntrySum g.transitionMatrix ≠ 7
  /-- Every one with entry sum at most `10` stretches by at least `plastic`. -/
  stretch_ge_of_le_ten : ∀ (g : GraphMap tet) (hg : g.IsIrreducibleTrainTrack),
    matrixEntrySum g.transitionMatrix ≤ 10 → plastic ≤ g.stretchFactor hg

section Search

/-- **Collatz–Wielandt bound.**  A nonnegative, nonzero, subinvariant vector (`μ x ≤ A x`) bounds
the Perron root from below. -/
lemma le_perronRoot_of_le_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (x : ι → ℝ) (μ : ℝ) (hx : ∀ i, 0 ≤ x i) (i₀ : ι) (hi₀ : 0 < x i₀)
    (h : ∀ i, μ * x i ≤ ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ x) i) :
    μ ≤ perronRoot A hA := by
  obtain ⟨-, w, -, -, hw, -, hAw, -⟩ := perronRoot_spec A hA
  have key := dotProduct_mulVec_transpose (A.map (Nat.cast : ℕ → ℝ)) w x
  rw [hAw, smul_dotProduct, smul_eq_mul] at key
  have hs : 0 < w ⬝ᵥ x :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hx i))
      ⟨i₀, Finset.mem_univ _, mul_pos (hw i₀) hi₀⟩
  have hle : μ * (w ⬝ᵥ x) ≤ w ⬝ᵥ ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ x) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc μ * (w i * x i) = w i * (μ * x i) := by ring
      _ ≤ w i * ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ x) i := mul_le_mul_of_nonneg_left (h i) (hw i).le
  rw [key] at hle
  exact le_of_mul_le_mul_right hle hs

/-! ### Enumerating edge paths -/

/-- All twelve oriented edges of `K₄`. -/
def allLetters : List (Fin 6 × Bool) :=
  [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false),
   (3, true), (3, false), (4, true), (4, false), (5, true), (5, false)]

/-- `[0, 1, 2, 3, 4, 5]`, written out for the kernel. -/
def fin6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]

lemma mem_allLetters (a : Fin 6 × Bool) : a ∈ allLetters := by
  rcases a with ⟨e, b⟩
  fin_cases e <;> cases b <;> decide

/-- All edge paths of length `n` starting at `u`. -/
def walksFrom : Fin 4 → ℕ → List (List (Fin 6 × Bool))
  | _, 0 => [[]]
  | u, n + 1 => (allLetters.filter fun a => tet.start a = u).flatMap fun a =>
      (walksFrom (tet.finish a) n).map (a :: ·)

lemma mem_walksFrom : ∀ (l : List (Fin 6 × Bool)) (u w : Fin 4),
    tet.IsPath u w l → l ∈ walksFrom u l.length
  | [], u, w, _ => by simp [walksFrom]
  | a :: l, u, w, h => by
    rw [Graph.isPath_cons] at h
    simp only [walksFrom, List.length_cons, List.mem_flatMap, List.mem_filter, List.mem_map]
    exact ⟨a, ⟨mem_allLetters a, decide_eq_true h.1⟩, l, mem_walksFrom l _ w h.2, rfl⟩

/-- All reduced edge paths of `K₄` of length `1 … 5`, indexed as `pathTable[u][w][n - 1]`
(generated, then checked against `walksFrom` by `ptab_spec`). -/
def pathTable : List (List (List (List (List (Fin 6 × Bool))))) := [
    [
      [[],
       [],
       [[(0, true), (1, true), (2, true)], [(0, true), (4, false), (3, true)], [(2, false), (1, false), (0, false)], [(2, false), (5, false), (3, true)], [(3, false), (4, true), (0, false)], [(3, false), (5, true), (2, true)]],
       [[(0, true), (1, true), (5, false), (3, true)], [(0, true), (4, false), (5, true), (2, true)], [(2, false), (1, false), (4, false), (3, true)], [(2, false), (5, false), (4, true), (0, false)], [(3, false), (4, true), (1, true), (2, true)], [(3, false), (5, true), (1, false), (0, false)]],
       [[(0, true), (1, true), (5, false), (4, true), (0, false)], [(0, true), (4, false), (5, true), (1, false), (0, false)], [(2, false), (1, false), (4, false), (5, true), (2, true)], [(2, false), (5, false), (4, true), (1, true), (2, true)], [(3, false), (4, true), (1, true), (5, false), (3, true)], [(3, false), (5, true), (1, false), (4, false), (3, true)]]],
      [[[(0, true)]],
       [[(2, false), (1, false)], [(3, false), (4, true)]],
       [[(2, false), (5, false), (4, true)], [(3, false), (5, true), (1, false)]],
       [[(0, true), (1, true), (2, true), (0, true)], [(0, true), (1, true), (5, false), (4, true)], [(0, true), (4, false), (3, true), (0, true)], [(0, true), (4, false), (5, true), (1, false)], [(2, false), (5, false), (3, true), (0, true)], [(3, false), (5, true), (2, true), (0, true)]],
       [[(0, true), (1, true), (2, true), (3, false), (4, true)], [(0, true), (1, true), (5, false), (3, true), (0, true)], [(0, true), (4, false), (3, true), (2, false), (1, false)], [(0, true), (4, false), (5, true), (2, true), (0, true)], [(2, false), (1, false), (0, false), (2, false), (1, false)], [(2, false), (1, false), (0, false), (3, false), (4, true)], [(2, false), (1, false), (4, false), (3, true), (0, true)], [(2, false), (1, false), (4, false), (5, true), (1, false)], [(2, false), (5, false), (3, true), (2, false), (1, false)], [(3, false), (4, true), (0, false), (2, false), (1, false)], [(3, false), (4, true), (0, false), (3, false), (4, true)], [(3, false), (4, true), (1, true), (2, true), (0, true)], [(3, false), (4, true), (1, true), (5, false), (4, true)], [(3, false), (5, true), (2, true), (3, false), (4, true)]]],
      [[[(2, false)]],
       [[(0, true), (1, true)], [(3, false), (5, true)]],
       [[(0, true), (4, false), (5, true)], [(3, false), (4, true), (1, true)]],
       [[(0, true), (4, false), (3, true), (2, false)], [(2, false), (1, false), (0, false), (2, false)], [(2, false), (1, false), (4, false), (5, true)], [(2, false), (5, false), (3, true), (2, false)], [(2, false), (5, false), (4, true), (1, true)], [(3, false), (4, true), (0, false), (2, false)]],
       [[(0, true), (1, true), (2, true), (0, true), (1, true)], [(0, true), (1, true), (2, true), (3, false), (5, true)], [(0, true), (1, true), (5, false), (3, true), (2, false)], [(0, true), (1, true), (5, false), (4, true), (1, true)], [(0, true), (4, false), (3, true), (0, true), (1, true)], [(2, false), (1, false), (0, false), (3, false), (5, true)], [(2, false), (1, false), (4, false), (3, true), (2, false)], [(2, false), (5, false), (3, true), (0, true), (1, true)], [(2, false), (5, false), (4, true), (0, false), (2, false)], [(3, false), (4, true), (0, false), (3, false), (5, true)], [(3, false), (5, true), (1, false), (0, false), (2, false)], [(3, false), (5, true), (1, false), (4, false), (5, true)], [(3, false), (5, true), (2, true), (0, true), (1, true)], [(3, false), (5, true), (2, true), (3, false), (5, true)]]],
      [[[(3, false)]],
       [[(0, true), (4, false)], [(2, false), (5, false)]],
       [[(0, true), (1, true), (5, false)], [(2, false), (1, false), (4, false)]],
       [[(0, true), (1, true), (2, true), (3, false)], [(2, false), (1, false), (0, false), (3, false)], [(3, false), (4, true), (0, false), (3, false)], [(3, false), (4, true), (1, true), (5, false)], [(3, false), (5, true), (1, false), (4, false)], [(3, false), (5, true), (2, true), (3, false)]],
       [[(0, true), (1, true), (2, true), (0, true), (4, false)], [(0, true), (4, false), (3, true), (0, true), (4, false)], [(0, true), (4, false), (3, true), (2, false), (5, false)], [(0, true), (4, false), (5, true), (1, false), (4, false)], [(0, true), (4, false), (5, true), (2, true), (3, false)], [(2, false), (1, false), (0, false), (2, false), (5, false)], [(2, false), (5, false), (3, true), (0, true), (4, false)], [(2, false), (5, false), (3, true), (2, false), (5, false)], [(2, false), (5, false), (4, true), (0, false), (3, false)], [(2, false), (5, false), (4, true), (1, true), (5, false)], [(3, false), (4, true), (0, false), (2, false), (5, false)], [(3, false), (4, true), (1, true), (2, true), (3, false)], [(3, false), (5, true), (1, false), (0, false), (3, false)], [(3, false), (5, true), (2, true), (0, true), (4, false)]]]],
    [
      [[[(0, false)]],
       [[(1, true), (2, true)], [(4, false), (3, true)]],
       [[(1, true), (5, false), (3, true)], [(4, false), (5, true), (2, true)]],
       [[(0, false), (2, false), (1, false), (0, false)], [(0, false), (2, false), (5, false), (3, true)], [(0, false), (3, false), (4, true), (0, false)], [(0, false), (3, false), (5, true), (2, true)], [(1, true), (5, false), (4, true), (0, false)], [(4, false), (5, true), (1, false), (0, false)]],
       [[(0, false), (2, false), (1, false), (4, false), (3, true)], [(0, false), (2, false), (5, false), (4, true), (0, false)], [(0, false), (3, false), (4, true), (1, true), (2, true)], [(0, false), (3, false), (5, true), (1, false), (0, false)], [(1, true), (2, true), (0, true), (1, true), (2, true)], [(1, true), (2, true), (0, true), (4, false), (3, true)], [(1, true), (2, true), (3, false), (4, true), (0, false)], [(1, true), (2, true), (3, false), (5, true), (2, true)], [(1, true), (5, false), (4, true), (1, true), (2, true)], [(4, false), (3, true), (0, true), (1, true), (2, true)], [(4, false), (3, true), (0, true), (4, false), (3, true)], [(4, false), (3, true), (2, false), (1, false), (0, false)], [(4, false), (3, true), (2, false), (5, false), (3, true)], [(4, false), (5, true), (1, false), (4, false), (3, true)]]],
      [[],
       [],
       [[(0, false), (2, false), (1, false)], [(0, false), (3, false), (4, true)], [(1, true), (2, true), (0, true)], [(1, true), (5, false), (4, true)], [(4, false), (3, true), (0, true)], [(4, false), (5, true), (1, false)]],
       [[(0, false), (2, false), (5, false), (4, true)], [(0, false), (3, false), (5, true), (1, false)], [(1, true), (2, true), (3, false), (4, true)], [(1, true), (5, false), (3, true), (0, true)], [(4, false), (3, true), (2, false), (1, false)], [(4, false), (5, true), (2, true), (0, true)]],
       [[(0, false), (2, false), (5, false), (3, true), (0, true)], [(0, false), (3, false), (5, true), (2, true), (0, true)], [(1, true), (2, true), (3, false), (5, true), (1, false)], [(1, true), (5, false), (3, true), (2, false), (1, false)], [(4, false), (3, true), (2, false), (5, false), (4, true)], [(4, false), (5, true), (2, true), (3, false), (4, true)]]],
      [[[(1, true)]],
       [[(0, false), (2, false)], [(4, false), (5, true)]],
       [[(0, false), (3, false), (5, true)], [(4, false), (3, true), (2, false)]],
       [[(0, false), (3, false), (4, true), (1, true)], [(1, true), (2, true), (0, true), (1, true)], [(1, true), (2, true), (3, false), (5, true)], [(1, true), (5, false), (3, true), (2, false)], [(1, true), (5, false), (4, true), (1, true)], [(4, false), (3, true), (0, true), (1, true)]],
       [[(0, false), (2, false), (1, false), (0, false), (2, false)], [(0, false), (2, false), (1, false), (4, false), (5, true)], [(0, false), (2, false), (5, false), (3, true), (2, false)], [(0, false), (2, false), (5, false), (4, true), (1, true)], [(0, false), (3, false), (4, true), (0, false), (2, false)], [(1, true), (2, true), (0, true), (4, false), (5, true)], [(1, true), (2, true), (3, false), (4, true), (1, true)], [(1, true), (5, false), (3, true), (0, true), (1, true)], [(1, true), (5, false), (4, true), (0, false), (2, false)], [(4, false), (3, true), (0, true), (4, false), (5, true)], [(4, false), (5, true), (1, false), (0, false), (2, false)], [(4, false), (5, true), (1, false), (4, false), (5, true)], [(4, false), (5, true), (2, true), (0, true), (1, true)], [(4, false), (5, true), (2, true), (3, false), (5, true)]]],
      [[[(4, false)]],
       [[(0, false), (3, false)], [(1, true), (5, false)]],
       [[(0, false), (2, false), (5, false)], [(1, true), (2, true), (3, false)]],
       [[(0, false), (2, false), (1, false), (4, false)], [(1, true), (2, true), (0, true), (4, false)], [(4, false), (3, true), (0, true), (4, false)], [(4, false), (3, true), (2, false), (5, false)], [(4, false), (5, true), (1, false), (4, false)], [(4, false), (5, true), (2, true), (3, false)]],
       [[(0, false), (2, false), (1, false), (0, false), (3, false)], [(0, false), (3, false), (4, true), (0, false), (3, false)], [(0, false), (3, false), (4, true), (1, true), (5, false)], [(0, false), (3, false), (5, true), (1, false), (4, false)], [(0, false), (3, false), (5, true), (2, true), (3, false)], [(1, true), (2, true), (0, true), (1, true), (5, false)], [(1, true), (5, false), (3, true), (0, true), (4, false)], [(1, true), (5, false), (3, true), (2, false), (5, false)], [(1, true), (5, false), (4, true), (0, false), (3, false)], [(1, true), (5, false), (4, true), (1, true), (5, false)], [(4, false), (3, true), (0, true), (1, true), (5, false)], [(4, false), (3, true), (2, false), (1, false), (4, false)], [(4, false), (5, true), (1, false), (0, false), (3, false)], [(4, false), (5, true), (2, true), (0, true), (4, false)]]]],
    [
      [[[(2, true)]],
       [[(1, false), (0, false)], [(5, false), (3, true)]],
       [[(1, false), (4, false), (3, true)], [(5, false), (4, true), (0, false)]],
       [[(1, false), (4, false), (5, true), (2, true)], [(2, true), (0, true), (1, true), (2, true)], [(2, true), (0, true), (4, false), (3, true)], [(2, true), (3, false), (4, true), (0, false)], [(2, true), (3, false), (5, true), (2, true)], [(5, false), (4, true), (1, true), (2, true)]],
       [[(1, false), (0, false), (2, false), (1, false), (0, false)], [(1, false), (0, false), (2, false), (5, false), (3, true)], [(1, false), (0, false), (3, false), (4, true), (0, false)], [(1, false), (0, false), (3, false), (5, true), (2, true)], [(1, false), (4, false), (5, true), (1, false), (0, false)], [(2, true), (0, true), (1, true), (5, false), (3, true)], [(2, true), (0, true), (4, false), (5, true), (2, true)], [(2, true), (3, false), (4, true), (1, true), (2, true)], [(2, true), (3, false), (5, true), (1, false), (0, false)], [(5, false), (3, true), (0, true), (1, true), (2, true)], [(5, false), (3, true), (0, true), (4, false), (3, true)], [(5, false), (3, true), (2, false), (1, false), (0, false)], [(5, false), (3, true), (2, false), (5, false), (3, true)], [(5, false), (4, true), (1, true), (5, false), (3, true)]]],
      [[[(1, false)]],
       [[(2, true), (0, true)], [(5, false), (4, true)]],
       [[(2, true), (3, false), (4, true)], [(5, false), (3, true), (0, true)]],
       [[(1, false), (0, false), (2, false), (1, false)], [(1, false), (0, false), (3, false), (4, true)], [(1, false), (4, false), (3, true), (0, true)], [(1, false), (4, false), (5, true), (1, false)], [(2, true), (3, false), (5, true), (1, false)], [(5, false), (3, true), (2, false), (1, false)]],
       [[(1, false), (0, false), (2, false), (5, false), (4, true)], [(1, false), (0, false), (3, false), (5, true), (1, false)], [(1, false), (4, false), (3, true), (2, false), (1, false)], [(1, false), (4, false), (5, true), (2, true), (0, true)], [(2, true), (0, true), (1, true), (2, true), (0, true)], [(2, true), (0, true), (1, true), (5, false), (4, true)], [(2, true), (0, true), (4, false), (3, true), (0, true)], [(2, true), (0, true), (4, false), (5, true), (1, false)], [(2, true), (3, false), (5, true), (2, true), (0, true)], [(5, false), (3, true), (2, false), (5, false), (4, true)], [(5, false), (4, true), (0, false), (2, false), (1, false)], [(5, false), (4, true), (0, false), (3, false), (4, true)], [(5, false), (4, true), (1, true), (2, true), (0, true)], [(5, false), (4, true), (1, true), (5, false), (4, true)]]],
      [[],
       [],
       [[(1, false), (0, false), (2, false)], [(1, false), (4, false), (5, true)], [(2, true), (0, true), (1, true)], [(2, true), (3, false), (5, true)], [(5, false), (3, true), (2, false)], [(5, false), (4, true), (1, true)]],
       [[(1, false), (0, false), (3, false), (5, true)], [(1, false), (4, false), (3, true), (2, false)], [(2, true), (0, true), (4, false), (5, true)], [(2, true), (3, false), (4, true), (1, true)], [(5, false), (3, true), (0, true), (1, true)], [(5, false), (4, true), (0, false), (2, false)]],
       [[(1, false), (0, false), (3, false), (4, true), (1, true)], [(1, false), (4, false), (3, true), (0, true), (1, true)], [(2, true), (0, true), (4, false), (3, true), (2, false)], [(2, true), (3, false), (4, true), (0, false), (2, false)], [(5, false), (3, true), (0, true), (4, false), (5, true)], [(5, false), (4, true), (0, false), (3, false), (5, true)]]],
      [[[(5, false)]],
       [[(1, false), (4, false)], [(2, true), (3, false)]],
       [[(1, false), (0, false), (3, false)], [(2, true), (0, true), (4, false)]],
       [[(1, false), (0, false), (2, false), (5, false)], [(2, true), (0, true), (1, true), (5, false)], [(5, false), (3, true), (0, true), (4, false)], [(5, false), (3, true), (2, false), (5, false)], [(5, false), (4, true), (0, false), (3, false)], [(5, false), (4, true), (1, true), (5, false)]],
       [[(1, false), (0, false), (2, false), (1, false), (4, false)], [(1, false), (4, false), (3, true), (0, true), (4, false)], [(1, false), (4, false), (3, true), (2, false), (5, false)], [(1, false), (4, false), (5, true), (1, false), (4, false)], [(1, false), (4, false), (5, true), (2, true), (3, false)], [(2, true), (0, true), (1, true), (2, true), (3, false)], [(2, true), (3, false), (4, true), (0, false), (3, false)], [(2, true), (3, false), (4, true), (1, true), (5, false)], [(2, true), (3, false), (5, true), (1, false), (4, false)], [(2, true), (3, false), (5, true), (2, true), (3, false)], [(5, false), (3, true), (0, true), (1, true), (5, false)], [(5, false), (3, true), (2, false), (1, false), (4, false)], [(5, false), (4, true), (0, false), (2, false), (5, false)], [(5, false), (4, true), (1, true), (2, true), (3, false)]]]],
    [
      [[[(3, true)]],
       [[(4, true), (0, false)], [(5, true), (2, true)]],
       [[(4, true), (1, true), (2, true)], [(5, true), (1, false), (0, false)]],
       [[(3, true), (0, true), (1, true), (2, true)], [(3, true), (0, true), (4, false), (3, true)], [(3, true), (2, false), (1, false), (0, false)], [(3, true), (2, false), (5, false), (3, true)], [(4, true), (1, true), (5, false), (3, true)], [(5, true), (1, false), (4, false), (3, true)]],
       [[(3, true), (0, true), (1, true), (5, false), (3, true)], [(3, true), (0, true), (4, false), (5, true), (2, true)], [(3, true), (2, false), (1, false), (4, false), (3, true)], [(3, true), (2, false), (5, false), (4, true), (0, false)], [(4, true), (0, false), (2, false), (1, false), (0, false)], [(4, true), (0, false), (2, false), (5, false), (3, true)], [(4, true), (0, false), (3, false), (4, true), (0, false)], [(4, true), (0, false), (3, false), (5, true), (2, true)], [(4, true), (1, true), (5, false), (4, true), (0, false)], [(5, true), (1, false), (4, false), (5, true), (2, true)], [(5, true), (2, true), (0, true), (1, true), (2, true)], [(5, true), (2, true), (0, true), (4, false), (3, true)], [(5, true), (2, true), (3, false), (4, true), (0, false)], [(5, true), (2, true), (3, false), (5, true), (2, true)]]],
      [[[(4, true)]],
       [[(3, true), (0, true)], [(5, true), (1, false)]],
       [[(3, true), (2, false), (1, false)], [(5, true), (2, true), (0, true)]],
       [[(3, true), (2, false), (5, false), (4, true)], [(4, true), (0, false), (2, false), (1, false)], [(4, true), (0, false), (3, false), (4, true)], [(4, true), (1, true), (2, true), (0, true)], [(4, true), (1, true), (5, false), (4, true)], [(5, true), (2, true), (3, false), (4, true)]],
       [[(3, true), (0, true), (1, true), (2, true), (0, true)], [(3, true), (0, true), (1, true), (5, false), (4, true)], [(3, true), (0, true), (4, false), (3, true), (0, true)], [(3, true), (0, true), (4, false), (5, true), (1, false)], [(3, true), (2, false), (5, false), (3, true), (0, true)], [(4, true), (0, false), (2, false), (5, false), (4, true)], [(4, true), (0, false), (3, false), (5, true), (1, false)], [(4, true), (1, true), (2, true), (3, false), (4, true)], [(4, true), (1, true), (5, false), (3, true), (0, true)], [(5, true), (1, false), (0, false), (2, false), (1, false)], [(5, true), (1, false), (0, false), (3, false), (4, true)], [(5, true), (1, false), (4, false), (3, true), (0, true)], [(5, true), (1, false), (4, false), (5, true), (1, false)], [(5, true), (2, true), (3, false), (5, true), (1, false)]]],
      [[[(5, true)]],
       [[(3, true), (2, false)], [(4, true), (1, true)]],
       [[(3, true), (0, true), (1, true)], [(4, true), (0, false), (2, false)]],
       [[(3, true), (0, true), (4, false), (5, true)], [(4, true), (0, false), (3, false), (5, true)], [(5, true), (1, false), (0, false), (2, false)], [(5, true), (1, false), (4, false), (5, true)], [(5, true), (2, true), (0, true), (1, true)], [(5, true), (2, true), (3, false), (5, true)]],
       [[(3, true), (0, true), (4, false), (3, true), (2, false)], [(3, true), (2, false), (1, false), (0, false), (2, false)], [(3, true), (2, false), (1, false), (4, false), (5, true)], [(3, true), (2, false), (5, false), (3, true), (2, false)], [(3, true), (2, false), (5, false), (4, true), (1, true)], [(4, true), (0, false), (3, false), (4, true), (1, true)], [(4, true), (1, true), (2, true), (0, true), (1, true)], [(4, true), (1, true), (2, true), (3, false), (5, true)], [(4, true), (1, true), (5, false), (3, true), (2, false)], [(4, true), (1, true), (5, false), (4, true), (1, true)], [(5, true), (1, false), (0, false), (3, false), (5, true)], [(5, true), (1, false), (4, false), (3, true), (2, false)], [(5, true), (2, true), (0, true), (4, false), (5, true)], [(5, true), (2, true), (3, false), (4, true), (1, true)]]],
      [[],
       [],
       [[(3, true), (0, true), (4, false)], [(3, true), (2, false), (5, false)], [(4, true), (0, false), (3, false)], [(4, true), (1, true), (5, false)], [(5, true), (1, false), (4, false)], [(5, true), (2, true), (3, false)]],
       [[(3, true), (0, true), (1, true), (5, false)], [(3, true), (2, false), (1, false), (4, false)], [(4, true), (0, false), (2, false), (5, false)], [(4, true), (1, true), (2, true), (3, false)], [(5, true), (1, false), (0, false), (3, false)], [(5, true), (2, true), (0, true), (4, false)]],
       [[(3, true), (0, true), (1, true), (2, true), (3, false)], [(3, true), (2, false), (1, false), (0, false), (3, false)], [(4, true), (0, false), (2, false), (1, false), (4, false)], [(4, true), (1, true), (2, true), (0, true), (4, false)], [(5, true), (1, false), (0, false), (2, false), (5, false)], [(5, true), (2, true), (0, true), (1, true), (5, false)]]]]]

/-- Reduced edge paths from `u` to `w` of length `n`, read off `pathTable`. -/
def ptab (u w : Fin 4) (n : ℕ) : List (List (Fin 6 × Bool)) :=
  ((pathTable.getD u.val []).getD w.val []).getD (n - 1) []

/-- `pathTable` contains every reduced path of length `1 … 5` (checked against `walksFrom`). -/
theorem ptab_complete : ∀ u w : Fin 4, ∀ n : Fin 5, ∀ l ∈ walksFrom u (n.val + 1),
    (decide (tet.IsPath u w l) && chainB redRel l) = true → l ∈ ptab u w (n.val + 1) := by
  decide +kernel

/-- All reduced edge paths from `u` to `w` of length between `1` and `m` (for `m ≤ 5`). -/
def cands (u w : Fin 4) (m : ℕ) : List (List (Fin 6 × Bool)) :=
  (List.range m).flatMap fun n => ptab u w (n + 1)

lemma chainB_of_isChain {α : Type} (R : α → α → Bool) :
    ∀ l : List α, l.IsChain (fun a b => R a b = true) → chainB R l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    simp only [chainB, Bool.and_eq_true]
    exact ⟨h.1, chainB_of_isChain R (b :: l) h.2⟩

lemma chainB_of_isReduced (l : List (Fin 6 × Bool)) (h : FreeGroup.IsReduced l) :
    chainB redRel l = true :=
  chainB_of_isChain redRel l (List.IsChain.imp (fun _ _ hab => decide_eq_true hab) h)

lemma mem_cands {u w : Fin 4} {l : List (Fin 6 × Bool)} {m : ℕ} (hp : tet.IsPath u w l)
    (hr : FreeGroup.IsReduced l) (h0 : l ≠ []) (hm : l.length ≤ m) (h5 : m ≤ 5) :
    l ∈ cands u w m := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil h0
  simp only [List.length_cons] at hm
  simp only [cands, List.mem_flatMap, List.mem_range]
  refine ⟨l'.length, by omega, ?_⟩
  have h := ptab_complete u w ⟨l'.length, by omega⟩ (a :: l') (mem_walksFrom (a :: l') u w hp)
  simp only [hp, decide_true, chainB_of_isReduced _ hr, Bool.and_self, forall_const] at h
  exact h

/-! ### Transition data of an edge assignment `E` -/

/-- The transition matrix of the edge assignment `E`. -/
def matD (E : Fin 6 → List (Fin 6 × Bool)) (i j : Fin 6) : ℕ :=
  (E i).countP fun a => a.1 = j

/-- A kernel-friendly sum over `Fin 6`. -/
def sum6 (f : Fin 6 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

lemma sum6_eq (f : Fin 6 → ℕ) : sum6 f = ∑ j, f j := by
  rw [Fin.sum_univ_six]; rfl

/-- The entry sum of `matD E` (the total length of the edge images). -/
def lenSum (E : Fin 6 → List (Fin 6 × Bool)) : ℕ := sum6 fun i => (E i).length

/-- `(matD E *ᵥ v) i`, computed directly from the path `E i`. -/
def mulD (E : Fin 6 → List (Fin 6 × Bool)) (v : Fin 6 → ℕ) (i : Fin 6) : ℕ :=
  (E i).foldr (fun a s => v a.1 + s) 0

lemma foldr_eq_sum (v : Fin 6 → ℕ) (l : List (Fin 6 × Bool)) :
    l.foldr (fun a s => v a.1 + s) 0 = ∑ j, (l.countP fun a => a.1 = j) * v j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, ih, add_comm]
    simp only [List.countP_cons, add_mul, Finset.sum_add_distrib, decide_eq_true_eq, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma mulD_eq (E : Fin 6 → List (Fin 6 × Bool)) (v : Fin 6 → ℕ) (i : Fin 6) :
    mulD E v i = ∑ j, matD E i j * v j :=
  foldr_eq_sum v (E i)

lemma tet_entrySum_eq_lenSum (g : GraphMap tet) :
    matrixEntrySum g.transitionMatrix = lenSum g.emap := by
  have h : matrixEntrySum g.transitionMatrix = ∑ i, outDeg g.transitionMatrix i := rfl
  rw [h, lenSum, sum6_eq]
  exact Finset.sum_congr rfl fun i _ => GraphMap.outDeg_transitionMatrix g i

lemma tet_mulVec_apply (g : GraphMap tet) (x : Fin 6 → ℝ) (i : Fin 6) :
    ((g.transitionMatrix.map (Nat.cast : ℕ → ℝ)) *ᵥ x) i = ∑ j, (matD g.emap i j : ℝ) * x j :=
  rfl

/-! ### Certificate 1: a closed proper set of edges (reducibility) -/

/-- Bitmask of the edges crossed by a path. -/
def maskOf (l : List (Fin 6 × Bool)) : ℕ := l.foldr (fun a m => m ||| 2 ^ a.1.val) 0

lemma testBit_maskOf {l : List (Fin 6 × Bool)} {j : Fin 6}
    (h : 0 < l.countP fun a => a.1 = j) : (maskOf l).testBit j = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [maskOf, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    by_cases ha : a.1 = j
    · right; rw [ha]; exact Nat.testBit_two_pow_self
    · left
      rw [List.countP_cons_of_neg (by simpa using ha)] at h
      exact ih h

/-- Bitmask of all edges crossed by the image of some edge. -/
def maskAll (E : Fin 6 → List (Fin 6 × Bool)) : ℕ :=
  maskOf (E 0) ||| maskOf (E 1) ||| maskOf (E 2) ||| maskOf (E 3) ||| maskOf (E 4) ||| maskOf (E 5)

/-- Every edge `j` has its bit set in `m`. -/
def coverB (m : ℕ) : Bool := fin6.all fun j => m.testBit j

lemma coverB_eq_true (g : GraphMap tet)
    (hirr : (g.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    coverB (maskAll g.emap) = true := by
  simp only [coverB, List.all_eq_true]
  intro j _
  obtain ⟨k, hk0, hk⟩ := (isIrreducible_nat_iff _).mp hirr j j
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  obtain ⟨i, -, hi⟩ := exists_last_edge _ hk
  have hm := testBit_maskOf (l := g.emap i) (j := j) hi
  simp only [maskAll, Nat.testBit_or, Bool.or_eq_true]
  fin_cases i <;> simp_all

/-- One step of the forward closure: add every edge crossed by the image of an edge in `C`. -/
def fwdStep (E : Fin 6 → List (Fin 6 × Bool)) (C : ℕ) : ℕ :=
  fin6.foldr (fun k m => if C.testBit k.val then m ||| maskOf (E k) else m) C

/-- One step of the backward closure: add every edge whose image crosses an edge in `C`. -/
def bwdStep (E : Fin 6 → List (Fin 6 × Bool)) (C : ℕ) : ℕ :=
  fin6.foldr (fun k m => if maskOf (E k) &&& C != 0 then m ||| 2 ^ k.val else m) C

/-- The edge set `C` (a bitmask) is closed under the transition digraph of `E`. -/
def closedB (E : Fin 6 → List (Fin 6 × Bool)) (C : ℕ) : Bool :=
  fin6.all fun k => !C.testBit k || (maskOf (E k) ||| C) == C

lemma closedB_spec {E : Fin 6 → List (Fin 6 × Bool)} {C : ℕ} (h : closedB E C = true)
    (k j : Fin 6) (hk : C.testBit k = true) (hkj : 0 < matD E k j) : C.testBit j = true := by
  simp only [closedB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    beq_iff_eq] at h
  have hk' := h k (by fin_cases k <;> decide)
  rw [hk] at hk'
  have hC := hk'.resolve_left (by simp)
  rw [← hC, Nat.testBit_or, testBit_maskOf hkj, Bool.true_or]

/-- `C` is a closed edge set containing some edge but missing another. -/
def properClosedB (E : Fin 6 → List (Fin 6 × Bool)) (C : ℕ) : Bool :=
  fin6.any (fun i => C.testBit i) && fin6.any (fun j => !C.testBit j) && closedB E C

/-- `true` if a closed proper edge set certifies that `matD E` is reducible: either the edges
reachable from `e0`, or the edges that cannot reach `e0` (only checked, never proved correct). -/
def notIrrB (E : Fin 6 → List (Fin 6 × Bool)) : Bool :=
  properClosedB E ((fwdStep E)^[5] 1) || properClosedB E (63 ^^^ (bwdStep E)^[5] 1)

lemma notIrrB_eq_false (g : GraphMap tet)
    (hirr : (g.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    notIrrB g.emap = false := by
  have hP : ∀ C, properClosedB g.emap C = false := by
    intro C
    rw [Bool.eq_false_iff]
    intro h
    simp only [properClosedB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    obtain ⟨⟨⟨i, -, hi⟩, j, -, hj⟩, hC⟩ := h
    have key : ∀ t (l : Fin 6), 0 < (g.transitionMatrix ^ t) i l → C.testBit l = true := by
      intro t
      induction t with
      | zero =>
        intro l hl
        rw [pow_zero, Matrix.one_apply] at hl
        split_ifs at hl with hil
        · exact hil ▸ hi
        · exact absurd hl (lt_irrefl 0)
      | succ t ih =>
        intro l hl
        obtain ⟨r, h1, h2⟩ := exists_last_edge _ hl
        exact closedB_spec hC r l (ih r h1) h2
    obtain ⟨k, -, hk⟩ := (isIrreducible_nat_iff _).mp hirr i j
    rw [key k j hk] at hj
    exact Bool.noConfusion hj
  simp only [notIrrB, hP, Bool.or_self]

/-! ### Certificate 2: an integer subinvariant vector with ratio `1.3248 > plastic` -/

/-- One step of power iteration for `1 + matD E`. -/
def stepR (E : Fin 6 → List (Fin 6 × Bool)) (v : List ℕ) : List ℕ :=
  fin6.map fun i : Fin 6 => v.getD i.val 0 + mulD E (fun j => v.getD j 0) i

/-- `(1 + M) ^ 6 *ᵥ 1`. -/
def vecR (E : Fin 6 → List (Fin 6 × Bool)) : List ℕ := (stepR E)^[6] (List.replicate 6 1)

/-- `v` is a nonzero vector with `1.3248 v ≤ M v`. -/
def CertR (E : Fin 6 → List (Fin 6 × Bool)) (v : List ℕ) : Prop :=
  0 < v.getD 0 0 ∧ ∀ i : Fin 6, 13248 * v.getD i 0 ≤ 10000 * mulD E (fun j => v.getD j 0) i

instance (E : Fin 6 → List (Fin 6 × Bool)) (v : List ℕ) : Decidable (CertR E v) :=
  inferInstanceAs (Decidable (0 < v.getD 0 0 ∧
    ∀ i : Fin 6, 13248 * v.getD i 0 ≤ 10000 * mulD E (fun j => v.getD j 0) i))

def certR (E : Fin 6 → List (Fin 6 × Bool)) : Bool := decide (CertR E (vecR E))

lemma plastic_lt_certR : plastic < 13248 / 10000 := by
  obtain ⟨h1, h3⟩ := plastic_spec
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg plastic),
    mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]

lemma certR_sound (g : GraphMap tet)
    (hirr : (g.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (h : certR g.emap = true) : plastic ≤ perronRoot g.transitionMatrix hirr := by
  have hc : CertR g.emap (vecR g.emap) := of_decide_eq_true h
  refine plastic_lt_certR.le.trans (le_perronRoot_of_le_mulVec _ hirr
    (fun j => ((vecR g.emap).getD j 0 : ℝ)) _ (fun _ => Nat.cast_nonneg _) 0
    (by exact_mod_cast hc.1) fun i => ?_)
  rw [tet_mulVec_apply]
  have hi : (13248 : ℝ) * ((vecR g.emap).getD i 0 : ℕ) ≤
      10000 * (mulD g.emap (fun j => (vecR g.emap).getD j 0) i : ℕ) := by
    exact_mod_cast hc.2 i
  have hm : ((mulD g.emap (fun j => (vecR g.emap).getD j 0) i : ℕ) : ℝ) =
      ∑ j, (matD g.emap i j : ℝ) * ((vecR g.emap).getD j 0 : ℝ) := by
    rw [mulD_eq]; push_cast; rfl
  rw [← hm]
  linarith

/-! ### Certificate 3: an exact subinvariant vector over `ℕ[plastic]` -/

/-- The candidate entries `1`, `plastic`, `plastic ^ 2`, as coefficient triples. -/
def coefTriples : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- `V j = (a, b, c)` stands for `a + b ρ + c ρ²`; since `ρ (a + b ρ + c ρ²) = c + (a + c) ρ + b ρ²`,
these inequalities say `ρ V ≤ M V` coefficientwise. -/
def CertP (E : Fin 6 → List (Fin 6 × Bool)) (V : Fin 6 → ℕ × ℕ × ℕ) : Prop :=
  0 < (V 0).1 + (V 0).2.1 + (V 0).2.2 ∧
  ∀ i : Fin 6, (V i).2.2 ≤ mulD E (fun j => (V j).1) i ∧
    (V i).1 + (V i).2.2 ≤ mulD E (fun j => (V j).2.1) i ∧
    (V i).2.1 ≤ mulD E (fun j => (V j).2.2) i

instance (E : Fin 6 → List (Fin 6 × Bool)) (V : Fin 6 → ℕ × ℕ × ℕ) : Decidable (CertP E V) :=
  inferInstanceAs (Decidable (0 < (V 0).1 + (V 0).2.1 + (V 0).2.2 ∧
    ∀ i : Fin 6, (V i).2.2 ≤ mulD E (fun j => (V j).1) i ∧
      (V i).1 + (V i).2.2 ≤ mulD E (fun j => (V j).2.1) i ∧
      (V i).2.1 ≤ mulD E (fun j => (V j).2.2) i))

def certP (E : Fin 6 → List (Fin 6 × Bool)) : Bool :=
  coefTriples.any fun t0 => coefTriples.any fun t1 => coefTriples.any fun t2 =>
  coefTriples.any fun t3 => coefTriples.any fun t4 => coefTriples.any fun t5 =>
    decide (CertP E fun j => [t0, t1, t2, t3, t4, t5].getD j.val (0, 0, 0))

lemma plastic_triple {a b c A B C : ℝ} (h1 : c ≤ A) (h2 : a + c ≤ B) (h3 : b ≤ C) :
    plastic * (a + b * plastic + c * plastic ^ 2) ≤ A + B * plastic + C * plastic ^ 2 := by
  have hp : 0 < plastic := by linarith [plastic_spec.1]
  have e : plastic * (a + b * plastic + c * plastic ^ 2) =
      c + (a + c) * plastic + b * plastic ^ 2 := by
    linear_combination c * plastic_cubic
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right h2 hp.le, mul_le_mul_of_nonneg_right h3 (sq_nonneg plastic)]

lemma certP_sound (g : GraphMap tet)
    (hirr : (g.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (h : certP g.emap = true) : plastic ≤ perronRoot g.transitionMatrix hirr := by
  simp only [certP, List.any_eq_true] at h
  obtain ⟨t0, -, t1, -, t2, -, t3, -, t4, -, t5, -, hV⟩ := h
  set V : Fin 6 → ℕ × ℕ × ℕ := fun j => [t0, t1, t2, t3, t4, t5].getD j.val (0, 0, 0)
  have hc : CertP g.emap V := of_decide_eq_true hV
  have hp : 1 < plastic := plastic_spec.1
  let x : Fin 6 → ℝ := fun j =>
    ((V j).1 : ℝ) + ((V j).2.1 : ℝ) * plastic + ((V j).2.2 : ℝ) * plastic ^ 2
  have hx : ∀ j, 0 ≤ x j := fun j => by positivity
  have hx0 : 0 < x 0 := by
    have h0 : (0 : ℝ) < ((V 0).1 : ℝ) + ((V 0).2.1 : ℝ) + ((V 0).2.2 : ℝ) := by
      exact_mod_cast hc.1
    have hb : ((V 0).2.1 : ℝ) ≤ ((V 0).2.1 : ℝ) * plastic :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hp.le
    have hc' : ((V 0).2.2 : ℝ) ≤ ((V 0).2.2 : ℝ) * plastic ^ 2 :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hp.le)
    show 0 < ((V 0).1 : ℝ) + ((V 0).2.1 : ℝ) * plastic + ((V 0).2.2 : ℝ) * plastic ^ 2
    linarith
  refine le_perronRoot_of_le_mulVec _ hirr x _ hx 0 hx0 fun i => ?_
  rw [tet_mulVec_apply]
  have hsplit : ∑ j, (matD g.emap i j : ℝ) * x j =
      (mulD g.emap (fun j => (V j).1) i : ℝ) + (mulD g.emap (fun j => (V j).2.1) i : ℝ) * plastic +
        (mulD g.emap (fun j => (V j).2.2) i : ℝ) * plastic ^ 2 := by
    simp only [x, mulD_eq, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  obtain ⟨h1, h2, h3⟩ := hc.2 i
  exact plastic_triple (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)

/-! ### Certificate 4: a backtracking iterate (not a train track) -/

/-- Image of an oriented edge under the edge assignment `E`. -/
def letterImgD (E : Fin 6 → List (Fin 6 × Bool)) (a : Fin 6 × Bool) : List (Fin 6 × Bool) :=
  if a.2 then E a.1 else FreeGroup.invRev (E a.1)

/-- `f^k(e)` for the edge assignment `E`, unreduced. -/
def iterD (E : Fin 6 → List (Fin 6 × Bool)) (k : ℕ) (e : Fin 6) : List (Fin 6 × Bool) :=
  (fun l => l.flatMap (letterImgD E))^[k] [(e, true)]

/-- `true` if some `f^k(e)` with `k ≤ 4` backtracks. -/
def notTTB (E : Fin 6 → List (Fin 6 × Bool)) : Bool :=
  [1, 2, 3, 4].any fun k => fin6.any fun e => !chainB redRel (iterD E k e)

lemma notTTB_eq_false (g : GraphMap tet) (htt : g.IsTrainTrack) : notTTB g.emap = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [notTTB, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨k, -, e, -, he⟩ := h
  have ht : chainB redRel (iterD g.emap k e) = true := chainB_of_isReduced _ (htt k e)
  rw [he] at ht
  exact Bool.noConfusion ht

/-! ### The enumeration -/

/-- For every candidate: reducible, or (entry sum `≠ 7` and (Perron root `≥ plastic` or not a
train track)). -/
def tetCheck (E : Fin 6 → List (Fin 6 × Bool)) : Bool :=
  notIrrB E || (lenSum E != 7 && (certR E || certP E || notTTB E))

/-- Candidate images of edge `e` under a map with vertex map `φ`, of length at most `m`. -/
def candE (φ : Fin 4 → Fin 4) (e : Fin 6) (m : ℕ) : List (List (Fin 6 × Bool)) :=
  cands (φ (tetSrc e)) (φ (tetTgt e)) m

/-- The edge assignment `e_i ↦ L[i]`. -/
def listE (L : List (List (Fin 6 × Bool))) : Fin 6 → List (Fin 6 × Bool) := fun i => L.getD i.val []

/-- Run `tetCheck` on every covering candidate with vertex map `φ` and entry sum `≤ 10`. -/
def checkPhi (φ : Fin 4 → Fin 4) : Bool :=
  (candE φ 0 5).all fun l0 =>
  (candE φ 1 (6 - l0.length)).all fun l1 =>
  (candE φ 2 (7 - l0.length - l1.length)).all fun l2 =>
  (candE φ 3 (8 - l0.length - l1.length - l2.length)).all fun l3 =>
  (candE φ 4 (9 - l0.length - l1.length - l2.length - l3.length)).all fun l4 =>
  (candE φ 5 (10 - l0.length - l1.length - l2.length - l3.length - l4.length)).all fun l5 =>
    !coverB (maskOf l0 ||| maskOf l1 ||| maskOf l2 ||| maskOf l3 ||| maskOf l4 ||| maskOf l5) ||
      tetCheck (listE [l0, l1, l2, l3, l4, l5])


set_option maxHeartbeats 10000000 in
/-- **The exhaustive check** (one kernel computation per vertex map `φ`; the elaborator only
splits into the `256` cases, hence the raised heartbeat limit). -/
theorem checkPhi_all (a b c d : Fin 4) : checkPhi ![a, b, c, d] = true := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

/-- Every map of `K₄` with entry sum `≤ 10` is one of the enumerated candidates, so it either
misses an edge or passes `tetCheck`. -/
theorem tet_leaf (g : GraphMap tet) (h : matrixEntrySum g.transitionMatrix ≤ 10) :
    coverB (maskAll g.emap) = false ∨ tetCheck g.emap = true := by
  have hsum := tet_entrySum_eq_lenSum g
  simp only [lenSum, sum6] at hsum
  have hl : ∀ i, 1 ≤ (g.emap i).length := fun i => List.length_pos_iff.mpr (g.ne_nil i)
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  have h3 := hl 3
  have h4 := hl 4
  have h5 := hl 5
  have mem : ∀ i m, (g.emap i).length ≤ m → m ≤ 5 → g.emap i ∈ candE g.vmap i m :=
    fun i _ hm hm5 => mem_cands (g.isPath i) (g.isReduced i) (g.ne_nil i) hm hm5
  have hφ : (![g.vmap 0, g.vmap 1, g.vmap 2, g.vmap 3] : Fin 4 → Fin 4) = g.vmap := by
    funext v
    fin_cases v <;> rfl
  have hc := checkPhi_all (g.vmap 0) (g.vmap 1) (g.vmap 2) (g.vmap 3)
  rw [hφ] at hc
  simp only [checkPhi, List.all_eq_true] at hc
  have hleaf := hc _ (mem 0 _ (by omega) (by omega)) _ (mem 1 _ (by omega) (by omega))
    _ (mem 2 _ (by omega) (by omega)) _ (mem 3 _ (by omega) (by omega))
    _ (mem 4 _ (by omega) (by omega)) _ (mem 5 _ (by omega) (by omega))
  have hE : listE [g.emap 0, g.emap 1, g.emap 2, g.emap 3, g.emap 4, g.emap 5] = g.emap := by
    funext i
    fin_cases i <;> rfl
  rw [hE, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hleaf
  exact hleaf

/-- **The finite range, proved.**  No irreducible map of `K₄` has entry sum `7`, and every
irreducible train track map with entry sum `≤ 10` stretches by at least `plastic`. -/
theorem tetFiniteRange : TetFiniteRange where
  entrySum_ne_seven g hg h7 := by
    have hcov := coverB_eq_true g hg.irreducible
    have hl : lenSum g.emap = 7 := (tet_entrySum_eq_lenSum g) ▸ h7
    rcases tet_leaf g (by omega) with h | h
    · rw [hcov] at h
      exact Bool.noConfusion h
    · simp [tetCheck, notIrrB_eq_false g hg.irreducible, hl] at h
  stretch_ge_of_le_ten g hg h := by
    have hcov := coverB_eq_true g hg.irreducible
    rcases tet_leaf g h with h' | h'
    · rw [hcov] at h'
      exact Bool.noConfusion h'
    · simp only [tetCheck, notIrrB_eq_false g hg.irreducible, notTTB_eq_false g hg.trainTrack,
        Bool.false_or, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true] at h'
      rcases h'.2 with hR | hP
      · exact certR_sound g hg.irreducible hR
      · exact certP_sound g hg.irreducible hP

end Search

/-! ## The Midas Conjecture for `K₄` -/

/-- Every irreducible expanding train track map of `K₄` has entry sum at least `8`. -/
theorem tet_eight_le_entrySum (g : GraphMap tet)
    (hg : g.IsIrreducibleTrainTrack) : 8 ≤ matrixEntrySum g.transitionMatrix := by
  have h7 := tet_seven_le_entrySum g hg
  have hne := tetFiniteRange.entrySum_ne_seven g hg
  omega

/-- Every irreducible expanding train track map of `K₄` stretches by at least `plastic`. -/
theorem tet_plastic_le_stretchFactor (g : GraphMap tet)
    (hg : g.IsIrreducibleTrainTrack) : plastic ≤ g.stretchFactor hg := by
  by_cases hs : matrixEntrySum g.transitionMatrix ≤ 10
  · exact tetFiniteRange.stretch_ge_of_le_ten g hg hs
  · exact tet_stretch_ge_of_eleven_le g hg (by omega)

/-- **The Midas Conjecture holds for the tetrahedron `K₄`**: `B` has both the smallest entry sum
(`8`) and the smallest stretch factor (`plastic`) among irreducible expanding train track maps. -/
theorem midas_tet : MidasConjecture tet := by
  intro _
  refine ⟨tetMap, tetMap_irreducibleTrainTrack, ?_, ?_⟩
  · intro g hg
    rw [tetMap_entrySum]
    exact tet_eight_le_entrySum g hg
  · intro g hg
    rw [tetMap_stretchFactor]
    exact tet_plastic_le_stretchFactor g hg

/-- `tetMatrix` is a train track transition matrix on `K₄`. -/
lemma tetMatrix_isTrainTrackTransition : IsTrainTrackTransition tet tetMatrix :=
  ⟨tetMap, tetMap_irreducibleTrainTrack, tetMap_transitionMatrix⟩

/-- Matrix-level Midas Conjecture for `K₄`. -/
theorem midasMatrix_tet : MidasConjectureMatrix tet :=
  midasConjectureMatrix_of_midasConjecture midas_tet

end TrainTrack
