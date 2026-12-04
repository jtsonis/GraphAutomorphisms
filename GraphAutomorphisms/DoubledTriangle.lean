import Loopless

open Matrix

/-!
# The doubled triangle and the Midas Conjecture

The **doubled triangle** `dtri` is the triangle on vertices `v0, v1, v2` with the edges at `v0`
doubled:

    e0, e1 : v0 → v1        e2, e3 : v0 → v2        e4 : v1 → v2

It is loopless, has `5` edges and fundamental group `F₃`. It was singled out by the exhaustive
search (`search/run_search.py`, row `r3v3_01_01_02_02_12` of `results/search_log.csv`): its minimal
stretch factor `μ₅ ≈ 1.1673`, the root of `x⁵ − x − 1`, is attained with the smallest possible
entry sum `6`. (`μ₅` is smaller than the plastic number, the minimum for the `3`-rose and `K₄`.)

## The candidate

On vertices `v0 ↦ v1 ↦ v2 ↦ v0`, and on edges

    e0 ↦ e4        e1 ↦ ē0 e2        e2 ↦ ē0        e3 ↦ ē1        e4 ↦ ē3

with homotopy inverse `e0 ↦ ē2, e1 ↦ ē3, e2 ↦ ē2 e1, e3 ↦ ē4, e4 ↦ e0`. Its transition matrix has
entry sum `6`, characteristic polynomial `x⁵ − x − 1`, and positive eigenvector
`(μ, μ⁴, 1, μ³, μ²)`.

## Main result

* `midas_dtri`: **the Midas Conjecture holds for the doubled triangle**, via the loopless criterion
  `Loopless.midas_of_loopless`.
-/

namespace TrainTrack

namespace DoubledTriangle

def dtriSrc : Fin 5 → Fin 3 | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1
def dtriTgt : Fin 5 → Fin 3 | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 2

/-- The doubled triangle. -/
abbrev dtri : Graph where
  V := Fin 3
  E := Fin 5
  src := dtriSrc
  tgt := dtriTgt

instance : Nonempty dtri.E := ⟨(0 : Fin 5)⟩

theorem dtri_loopless : Loopless.IsLoopless dtri := by
  intro e
  fin_cases e <;> decide

/-! ## The candidate map and its inverse -/

def dVmap : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0

def dEmap : Fin 5 → List (Fin 5 × Bool)
  | 0 => [(4, true)]
  | 1 => [(0, false), (2, true)]
  | 2 => [(0, false)]
  | 3 => [(1, false)]
  | 4 => [(3, false)]

def dVmapInv : Fin 3 → Fin 3 | 0 => 2 | 1 => 0 | 2 => 1

def dEmapInv : Fin 5 → List (Fin 5 × Bool)
  | 0 => [(2, false)]
  | 1 => [(3, false)]
  | 2 => [(2, false), (1, true)]
  | 3 => [(4, false)]
  | 4 => [(0, true)]

/-- Consecutive letters are not mutually inverse (checked by `decide`). -/
def redRel5 (a b : Fin 5 × Bool) : Bool := decide (a.1 = b.1 → a.2 = b.2)

lemma isReduced_of_chainB5 (l : List (Fin 5 × Bool)) (h : chainB redRel5 l = true) :
    FreeGroup.IsReduced l :=
  (isChain_of_chainB redRel5 l h).imp fun _ _ hab => of_decide_eq_true hab

theorem dEmap_path : ∀ e : Fin 5,
    dtri.IsPath (dVmap (dtriSrc e)) (dVmap (dtriTgt e)) (dEmap e) := by decide +kernel
theorem dEmap_ne_nil : ∀ e : Fin 5, dEmap e ≠ [] := by decide +kernel
theorem dEmap_chain : ∀ e : Fin 5, chainB redRel5 (dEmap e) = true := by decide +kernel

theorem dEmapInv_path : ∀ e : Fin 5,
    dtri.IsPath (dVmapInv (dtriSrc e)) (dVmapInv (dtriTgt e)) (dEmapInv e) := by decide +kernel
theorem dEmapInv_ne_nil : ∀ e : Fin 5, dEmapInv e ≠ [] := by decide +kernel
theorem dEmapInv_chain : ∀ e : Fin 5, chainB redRel5 (dEmapInv e) = true := by decide +kernel

/-- The candidate train track map of the doubled triangle. -/
def dMap : GraphMap dtri where
  vmap := dVmap
  emap := dEmap
  isPath := dEmap_path
  ne_nil := dEmap_ne_nil
  isReduced := fun e => isReduced_of_chainB5 _ (dEmap_chain e)

/-- Its homotopy inverse. -/
def dMapInv : GraphMap dtri where
  vmap := dVmapInv
  emap := dEmapInv
  isPath := dEmapInv_path
  ne_nil := dEmapInv_ne_nil
  isReduced := fun e => isReduced_of_chainB5 _ (dEmapInv_chain e)

/-! ## Homotopy equivalence -/

theorem d_inv_vmap : ∀ v : Fin 3, dVmapInv (dVmap v) = v := by decide

theorem d_inv_gf : ∀ e : Fin 5,
    FreeGroup.reduce (dMapInv.mapPath (dMap.emap e)) = [(e, true)] := by decide +kernel

theorem d_inv_fg : ∀ e : Fin 5,
    FreeGroup.reduce (dMap.mapPath (dMapInv.emap e)) = [(e, true)] := by decide +kernel

/-- If `g ∘ f` reduces edge `e` to itself then `g ∘ f` fixes the generator `e`. -/
lemma comp_aux {G : Graph} (f g : GraphMap G) (e : G.E)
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

lemma d_left_inv (x : FreeGroup dtri.E) : dMapInv.freeHom (dMap.freeHom x) = x := by
  have hcomp : dMapInv.freeHom.comp dMap.freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    exact comp_aux dMap dMapInv e (d_inv_gf e)
  have := DFunLike.congr_fun hcomp x
  simpa using this

lemma d_right_inv (x : FreeGroup dtri.E) : dMap.freeHom (dMapInv.freeHom x) = x := by
  have hcomp : dMap.freeHom.comp dMapInv.freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    exact comp_aux dMapInv dMap e (d_inv_fg e)
  have := DFunLike.congr_fun hcomp x
  simpa using this

theorem dMap_isHomotopyEquiv : dMap.IsHomotopyEquiv :=
  GraphMap.isHomotopyEquiv_of_inverse dMap dMapInv (fun v => d_inv_vmap v) d_left_inv d_right_inv

/-! ## Train track

The 20 turns taken by iterates of `dMap` are closed under the derivative and contain no
backtracking pair. -/

def goodTurns : List ((Fin 5 × Bool) × (Fin 5 × Bool)) :=
  [((0,false),(1,true)), ((0,false),(2,true)), ((0,false),(3,true)), ((0,true),(1,false)),
   ((0,true),(4,true)), ((1,false),(0,true)), ((1,false),(3,true)), ((1,true),(0,false)),
   ((1,true),(4,true)), ((2,false),(0,true)), ((2,true),(3,false)), ((2,true),(4,false)),
   ((3,false),(0,true)), ((3,false),(1,true)), ((3,true),(2,false)), ((3,true),(4,false)),
   ((4,false),(0,false)), ((4,false),(1,false)), ((4,true),(2,false)), ((4,true),(3,false))]

def dRb (x y : Fin 5 × Bool) : Bool := decide ((x, y) ∈ goodTurns)

abbrev dR (x y : dtri.Letter) : Prop := dRb x y = true

def dDF (a : dtri.Letter) : dtri.Letter := (dMap.letterImage a).headD a
def dDL (a : dtri.Letter) : dtri.Letter := (dMap.letterImage a).getLastD a

theorem dR_reduced : ∀ (e1 : Fin 5) (b1 : Bool) (e2 : Fin 5) (b2 : Bool),
    dR (e1, b1) (e2, b2) → (e1 = e2 → b1 = b2) := by decide +kernel

theorem dR_closed : ∀ (e1 : Fin 5) (b1 : Bool) (e2 : Fin 5) (b2 : Bool),
    dR (e1, b1) (e2, b2) → dR (dDL (e1, b1)) (dDF (e2, b2)) := by decide +kernel

theorem d_head_letterImage : ∀ (e : Fin 5) (b : Bool),
    (dMap.letterImage (e, b)).head? = some (dDF (e, b)) := by decide +kernel

theorem d_last_letterImage : ∀ (e : Fin 5) (b : Bool),
    (dMap.letterImage (e, b)).getLast? = some (dDL (e, b)) := by decide +kernel

theorem d_letterImage_ne_nil : ∀ (e : Fin 5) (b : Bool), dMap.letterImage (e, b) ≠ [] := by
  decide +kernel

theorem d_letterImage_chain : ∀ (e : Fin 5) (b : Bool),
    chainB dRb (dMap.letterImage (e, b)) = true := by decide +kernel

lemma d_letterImage (a : dtri.Letter) :
    (dMap.letterImage a).IsChain dR ∧
      (∀ y ∈ (dMap.letterImage a).head?, y = dDF a) ∧
      (∀ y ∈ (dMap.letterImage a).getLast?, y = dDL a) ∧
      dMap.letterImage a ≠ [] := by
  rcases a with ⟨e, b⟩
  refine ⟨isChain_of_chainB dRb _ (d_letterImage_chain e b), ?_, ?_,
    d_letterImage_ne_nil e b⟩
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [d_head_letterImage] at h
    exact (Option.some.inj h).symm
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [d_last_letterImage] at h
    exact (Option.some.inj h).symm

lemma d_mapPath_isChain :
    ∀ l : List dtri.Letter, l.IsChain dR → (dMap.mapPath l).IsChain dR
  | [], _ => by simp [GraphMap.mapPath_nil]
  | [a], _ => by
    rw [GraphMap.mapPath_cons, GraphMap.mapPath_nil, List.append_nil]
    exact (d_letterImage a).1
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := d_mapPath_isChain (b :: l) h.2
    rw [GraphMap.mapPath_cons]
    refine List.isChain_append.mpr ⟨(d_letterImage a).1, ih, ?_⟩
    intro x hx y hy
    rw [GraphMap.mapPath_cons,
      List.head?_append_of_ne_nil _ (d_letterImage b).2.2.2] at hy
    rw [(d_letterImage a).2.2.1 x hx, (d_letterImage b).2.1 y hy]
    exact dR_closed a.1 a.2 b.1 b.2 h.1

theorem dMap_isTrainTrack : dMap.IsTrainTrack := by
  have hchain : ∀ k e, (dMap.iterate k e).IsChain dR := by
    intro k e
    induction k with
    | zero => exact List.isChain_singleton _
    | succ k ih =>
      rw [GraphMap.iterate_succ]
      exact d_mapPath_isChain _ ih
  intro k e
  exact (hchain k e).imp fun a b h hab => dR_reduced a.1 a.2 b.1 b.2 h hab

/-! ## The transition matrix: irreducible, entry sum `6`, Perron root `μ₅` -/

def dMatrix : Matrix (Fin 5) (Fin 5) ℕ :=
  !![0, 0, 0, 0, 1;
     1, 0, 1, 0, 0;
     1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 0, 1, 0]

theorem d_transition_entries (i j : Fin 5) :
    (dEmap i).countP (fun a => a.1 = j) = dMatrix i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma dMap_transitionMatrix : dMap.transitionMatrix = dMatrix := by
  ext i j
  exact d_transition_entries i j

theorem dMap_entrySum : matrixEntrySum dMap.transitionMatrix = 6 := by
  rw [dMap_transitionMatrix]
  unfold matrixEntrySum
  decide +kernel

/-- The Hamiltonian cycle `e0 → e4 → e3 → e1 → e2 → e0` of the transition digraph. -/
def cyc : Fin 5 → Fin 5 | 0 => 4 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 3

lemma dMatrix_step (i : Fin 5) : 0 < dMatrix i (cyc i) := by
  fin_cases i <;> decide

lemma dMatrix_pow_pos (k : ℕ) (i : Fin 5) : 0 < (dMatrix ^ (k + 1)) i (cyc^[k + 1] i) := by
  induction k with
  | zero => simpa using dMatrix_step i
  | succ k ih =>
    have h1 : 0 < (dMatrix ^ 1) (cyc^[k + 1] i) (cyc^[k + 1 + 1] i) := by
      rw [pow_one, Function.iterate_succ_apply' _ (k + 1)]
      exact dMatrix_step _
    exact pos_pow_add dMatrix ih h1

lemma d_cycle_reach : ∀ i j : Fin 5, ∃ k < 5, cyc^[k + 1] i = j := by decide

lemma dMatrix_irreducible : (dMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  refine (isIrreducible_nat_iff _).mpr fun i j => ?_
  obtain ⟨k, -, hk⟩ := d_cycle_reach i j
  exact ⟨k + 1, k.succ_pos, hk ▸ dMatrix_pow_pos k i⟩

lemma dMap_irreducible : (dMap.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [dMap_transitionMatrix]; exact dMatrix_irreducible

/-- `μ₅ ≈ 1.1673`, the real root `> 1` of `x⁵ = x + 1`. -/
noncomputable def mu5 : ℝ := RoseRoots.rosePerronRoot 5 (by norm_num)

lemma mu5_spec : 1 < mu5 ∧ mu5 ^ 5 - mu5 - 1 = 0 :=
  RoseRoots.rose_matrix_perron_root 5 (by norm_num)

lemma mu5_quintic : mu5 ^ 5 = mu5 + 1 := by linarith [mu5_spec.2]

lemma rosePerronRoot_congr {n m : ℕ} (h : n = m) (hn : 3 ≤ n) (hm : 3 ≤ m) :
    RoseRoots.rosePerronRoot n hn = RoseRoots.rosePerronRoot m hm := by
  subst h; rfl

/-- Perron eigenvector of `dMatrix` (row convention `M v = μ v`). -/
noncomputable def dVec : Fin 5 → ℝ := ![mu5, mu5 ^ 4, 1, mu5 ^ 3, mu5 ^ 2]

lemma dVec_pos : ∀ i, 0 < dVec i := by
  have hp : 0 < mu5 := by linarith [mu5_spec.1]
  intro i
  fin_cases i <;> simp [dVec] <;> positivity

lemma dVec_ne_zero : dVec ≠ 0 := by
  intro h
  have := congrFun h 2
  simp [dVec] at this

lemma d_eigenvector : (dMatrix.map (Nat.cast : ℕ → ℝ)) *ᵥ dVec = mu5 • dVec := by
  have h5 := mu5_quintic
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, dMatrix, dVec] <;>
    linarith

lemma dMatrix_perronRoot : perronRoot dMatrix dMatrix_irreducible = mu5 :=
  (perronRoot_unique _ _ dVec _ (fun i => (dVec_pos i).le) dVec_ne_zero d_eigenvector).symm

lemma dMap_perronRoot : perronRoot dMap.transitionMatrix dMap_irreducible = mu5 := by
  rw [perronRoot_congr dMap_transitionMatrix]
  exact dMatrix_perronRoot

/-- **The candidate is an irreducible expanding train track homotopy equivalence.** -/
theorem dMap_irreducibleTrainTrack : dMap.IsIrreducibleTrainTrack where
  homotopyEquiv := dMap_isHomotopyEquiv
  trainTrack := dMap_isTrainTrack
  irreducible := dMap_irreducible
  expanding := by rw [dMap_perronRoot]; exact mu5_spec.1

theorem dMap_stretchFactor : dMap.stretchFactor dMap_irreducibleTrainTrack = mu5 :=
  dMap_perronRoot

/-! ## The Midas Conjecture for the doubled triangle -/

lemma card_dtri_E : Fintype.card dtri.E = 5 := Fintype.card_fin 5

/-- **The Midas Conjecture holds for the doubled triangle.** The candidate has the smallest entry
sum (`6 = #E + 1`) and the smallest stretch factor (`μ₅`, the root of `x⁵ − x − 1`). -/
theorem midas_dtri : MidasConjecture dtri := by
  have hn : 3 ≤ Fintype.card dtri.E := by rw [card_dtri_E]; norm_num
  refine Loopless.midas_of_loopless dtri_loopless hn dMap dMap_irreducibleTrainTrack
    (by rw [dMap_entrySum, card_dtri_E]) ?_
  rw [dMap_stretchFactor]
  exact rosePerronRoot_congr card_dtri_E.symm _ _

/-- Every irreducible expanding train track map of the doubled triangle stretches by at least
`μ₅`. -/
theorem dtri_mu5_le_stretchFactor (g : GraphMap dtri) (hg : g.IsIrreducibleTrainTrack) :
    mu5 ≤ g.stretchFactor hg := by
  have hn : 3 ≤ Fintype.card dtri.E := by rw [card_dtri_E]; norm_num
  have h := Loopless.loopless_rose_le_stretchFactor dtri_loopless hn g hg
  rwa [rosePerronRoot_congr card_dtri_E hn (by norm_num : 3 ≤ 5)] at h

/-- Matrix-level Midas Conjecture for the doubled triangle. -/
theorem midasMatrix_dtri : MidasConjectureMatrix dtri :=
  midasConjectureMatrix_of_midasConjecture midas_dtri

end DoubledTriangle

end TrainTrack
