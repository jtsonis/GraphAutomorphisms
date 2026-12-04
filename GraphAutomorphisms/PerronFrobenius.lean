import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Sheaves.Presheaf

open Matrix

variable {ι : Type*} [Fintype ι]

lemma exists_pos_pow_one_add [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ∃ N : ℕ, ∀ i j, 0 < ((1 + A) ^ N) i j := by
  have hpow := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA
  choose k hk_pos hk using hpow
  let N : ℕ := Finset.univ.sup fun p : ι × ι => k p.1 p.2
  refine ⟨N, fun i j => ?_⟩
  have hle : k i j ≤ N := Finset.le_sup (f := fun p : ι × ι => k p.1 p.2) (Finset.mem_univ (i, j))
  have h1A_nonneg : ∀ a b, 0 ≤ (1 + A) a b := fun a b => by
    by_cases hab : a = b
    · subst hab
      rw [Matrix.add_apply, Matrix.one_apply_eq]
      exact add_nonneg zero_le_one (hA.nonneg a a)
    · simp only [hab, Matrix.add_apply, Matrix.one_apply_ne, Ne, not_false_eq_true, zero_add]
      exact hA.nonneg a b
  have hA_pow_nonneg : ∀ (m : ℕ) a b, 0 ≤ (A ^ m) a b := by
    intro m
    induction m with
    | zero =>
      intro a b
      by_cases hab : a = b <;> simp [hab]
    | succ m ih =>
      intro a b
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hA.nonneg c b)
  have h1A_pow_nonneg : ∀ (m : ℕ) a b, 0 ≤ ((1 + A) ^ m) a b := by
    intro m
    induction m with
    | zero =>
      intro a b
      by_cases hab : a = b <;> simp [hab]
    | succ m ih =>
      intro a b
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (h1A_nonneg c b)
  have hA_le : ∀ (m : ℕ) a b, (A ^ m) a b ≤ ((1 + A) ^ m) a b := by
    intro m
    induction m with
    | zero =>
      intro a b
      simp
    | succ m ih =>
      intro a b
      simp only [pow_succ, Matrix.mul_apply]
      apply Finset.sum_le_sum
      intro c _
      have h2 : A c b ≤ (1 + A) c b := by
        by_cases hcb : c = b <;> simp [hcb]
      exact mul_le_mul (ih a c) h2 (hA.nonneg c b) (le_trans (hA_pow_nonneg m a c) (ih a c))
  have hmono : ∀ (m n : ℕ), m ≤ n → ∀ a b, ((1 + A) ^ m) a b ≤ ((1 + A) ^ n) a b := by
    intro m n hmn
    induction hmn with
    | refl => intro a b; exact le_rfl
    | @step n hmn' ih =>
      intro a b
      have hstep : ((1 + A) ^ n) a b ≤ ((1 + A) ^ (n + 1)) a b := by
        calc ((1 + A) ^ n) a b
            = (((1 + A) ^ n) * (1 : Matrix ι ι ℝ)) a b := by rw [mul_one]
          _ = ∑ c, ((1 + A) ^ n) a c * (1 : Matrix ι ι ℝ) c b := by rw [Matrix.mul_apply]
          _ ≤ ∑ c, ((1 + A) ^ n) a c * (1 + A) c b := by
            apply Finset.sum_le_sum
            intro c _
            have h1le : (1 : Matrix ι ι ℝ) c b ≤ (1 + A) c b := by
              by_cases hcb : c = b
              · subst hcb
                rw [Matrix.add_apply, Matrix.one_apply_eq]
                exact le_add_of_nonneg_right (hA.nonneg c c)
              · simp [hcb, hA.nonneg c b]
            exact mul_le_mul_of_nonneg_left h1le (h1A_pow_nonneg n a c)
          _ = ((1 + A) ^ (n + 1)) a b := by rw [pow_succ, Matrix.mul_apply]
      exact le_trans (ih a b) hstep
  exact lt_of_lt_of_le (hk i j) (le_trans (hA_le (k i j) i j) (hmono (k i j) N hle i j))
lemma perron_frobenius_right [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ∃ (r : ℝ) (v : ι → ℝ), 0 < r ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = r • v := by
  classical
  obtain ⟨N, hB_pos⟩ := exists_pos_pow_one_add hA
  let B : Matrix ι ι ℝ := (1 + A) ^ N
  let S : Set (ι → ℝ) := { x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 }
  have cont_sum : ∀ (s : Finset ι) {g : ι → (ι → ℝ) → ℝ},
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun x => ∑ i ∈ s, g i x) := by
    intro s g hg
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  have hS_ne : S.Nonempty := by
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨fun i => if i = i₀ then 1 else 0, fun i => by dsimp; split_ifs <;> norm_num, ?_⟩
    simp
  have hS_compact : IsCompact S := by
    have hbox : IsCompact (Set.univ.pi fun (_ : ι) => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed S := by
      have heq : { x : ι → ℝ | ∀ i, 0 ≤ x i } = ⋂ i, (fun x : ι → ℝ => x i) ⁻¹' Set.Ici 0 := by
        ext x
        simp
      have h1 : IsClosed { x : ι → ℝ | ∀ i, 0 ≤ x i } := by
        rw [heq]
        exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
      have h2 : IsClosed { x : ι → ℝ | ∑ i, x i = 1 } :=
        isClosed_singleton.preimage (cont_sum Finset.univ fun i _ => continuous_apply i)
      exact h1.inter h2
    refine hbox.of_isClosed_subset hclosed fun x hx i _ => ?_
    exact ⟨hx.1 i, by
      simpa [hx.2] using Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)⟩
  have hBx_pos : ∀ x ∈ S, ∀ i, 0 < (B *ᵥ x) i := by
    intro x hx i
    have hx_pos : ∃ j₀, 0 < x j₀ := by
      by_contra h
      push Not at h
      have hx0 : ∀ j, x j = 0 := fun j => le_antisymm (h j) (hx.1 j)
      have hsum : ∑ j, x j = 0 := Finset.sum_eq_zero fun j _ => hx0 j
      linarith [hx.2]
    obtain ⟨j₀, hj₀⟩ := hx_pos
    have hterm : 0 < B i j₀ * x j₀ := mul_pos (hB_pos i j₀) hj₀
    have hle : B i j₀ * x j₀ ≤ ∑ j, B i j * x j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hB_pos i j)) (hx.1 j))
        (Finset.mem_univ j₀)
    simpa [Matrix.mulVec, dotProduct] using lt_of_lt_of_le hterm hle
  have hBsum_pos : ∀ x ∈ S, 0 < ∑ i, (B *ᵥ x) i := fun x hx =>
    Finset.sum_pos (fun i _ => hBx_pos x hx i) Finset.univ_nonempty
  let φ : (ι → ℝ) → (ι → ℝ) := fun x => (∑ i, (B *ᵥ x) i)⁻¹ • (B *ᵥ x)
  have hφ_cont : ContinuousOn φ S := by
    have hB_cont : Continuous (fun x : ι → ℝ => B *ᵥ x) :=
      continuous_pi fun i => cont_sum Finset.univ fun j _ =>
        continuous_const.mul (continuous_apply j)
    have hsum_cont : Continuous (fun x : ι → ℝ => ∑ i, (B *ᵥ x) i) :=
      cont_sum Finset.univ fun i _ => (continuous_apply i).comp hB_cont
    exact (ContinuousOn.inv₀ hsum_cont.continuousOn fun x hx =>
      ne_of_gt (hBsum_pos x hx)).smul hB_cont.continuousOn
  let K : Set (ι → ℝ) := φ '' S
  have hK_ne : K.Nonempty := hS_ne.image φ
  have hK_compact : IsCompact K := hS_compact.image_of_continuousOn hφ_cont
  have hK_prop : ∀ y ∈ K, y ∈ S ∧ ∀ i, 0 < y i := by
    rintro y ⟨x, hx, rfl⟩
    have hs : 0 < ∑ i, (B *ᵥ x) i := hBsum_pos x hx
    have hy_pos : ∀ i, 0 < φ x i := fun i =>
      mul_pos (inv_pos.mpr hs) (hBx_pos x hx i)
    refine ⟨⟨fun i => le_of_lt (hy_pos i), ?_⟩, hy_pos⟩
    simp only [φ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (ne_of_gt hs)
  let f : (ι → ℝ) → ℝ := fun y => Finset.univ.inf' Finset.univ_nonempty fun i => (A *ᵥ y) i / y i
  have hf_cont : ContinuousOn f K := by
    have hA_cont : Continuous (fun y : ι → ℝ => A *ᵥ y) :=
      continuous_pi fun i => cont_sum Finset.univ fun j _ =>
        continuous_const.mul (continuous_apply j)
    have hcomp : ∀ i, ContinuousOn (fun y : ι → ℝ => (A *ᵥ y) i / y i) K := fun i =>
      ((continuous_apply i).comp hA_cont).continuousOn.div
        (continuous_apply i).continuousOn (fun y hy => ne_of_gt ((hK_prop y hy).2 i))
    have hgen : ∀ (s : Finset ι) (hs : s.Nonempty),
        ContinuousOn (fun y => s.inf' hs fun i => (A *ᵥ y) i / y i) K := by
      intro s
      induction s using Finset.induction with
      | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
      | @insert a s ha ih =>
        intro hs_ins
        by_cases hs' : s.Nonempty
        · have heq : (fun y => (insert a s).inf' hs_ins fun i => (A *ᵥ y) i / y i) =
              fun y => ((A *ᵥ y) a / y a) ⊓ (s.inf' hs' fun i => (A *ᵥ y) i / y i) := by
            ext y
            exact Finset.inf'_insert hs' (f := fun i => (A *ᵥ y) i / y i)
          rw [heq]
          exact continuous_inf.comp_continuousOn ((hcomp a).prodMk (ih hs'))
        · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst hs_empty
          simpa using hcomp a
    exact hgen Finset.univ Finset.univ_nonempty
  obtain ⟨v, hvK, hv_max⟩ := hK_compact.exists_isMaxOn hK_ne hf_cont
  let r : ℝ := f v
  have hv_mem : v ∈ S := (hK_prop v hvK).1
  have hv_pos : ∀ i, 0 < v i := (hK_prop v hvK).2
  have hAv_pos : ∀ i, 0 < (A *ᵥ v) i := by
    intro i
    have hex : ∃ j, 0 < A i j := by
      by_cases hnt : Nontrivial ι
      · exact hA.exists_pos i
      · rw [not_nontrivial_iff_subsingleton] at hnt
        obtain ⟨k, hk_pos, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i i
        refine ⟨i, ?_⟩
        by_contra hle
        push Not at hle
        have hi0 : A i i = 0 := le_antisymm hle (hA.nonneg i i)
        have hA0 : A = 0 := by
          ext a b
          rw [Subsingleton.elim a i, Subsingleton.elim b i]
          exact hi0
        rw [hA0, zero_pow (Nat.pos_iff_ne_zero.mp hk_pos)] at hk
        exact lt_irrefl 0 hk
    obtain ⟨j, hj⟩ := hex
    have hterm : 0 < A i j * v j := mul_pos hj (hv_pos j)
    have hle : A i j * v j ≤ ∑ c, A i c * v c :=
      Finset.single_le_sum (fun c _ => mul_nonneg (hA.nonneg i c) (le_of_lt (hv_pos c)))
        (Finset.mem_univ j)
    simpa [Matrix.mulVec, dotProduct] using lt_of_lt_of_le hterm hle
  have hr_pos : 0 < r := by
    change 0 < Finset.univ.inf' Finset.univ_nonempty fun i => (A *ᵥ v) i / v i
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hAv_pos i) (hv_pos i)
  have hr_le : ∀ i, r * v i ≤ (A *ᵥ v) i := fun i => by
    have hle : r ≤ (A *ᵥ v) i / v i :=
      Finset.inf'_le (fun j => (A *ᵥ v) j / v j) (Finset.mem_univ i)
    exact (le_div_iff₀ (hv_pos i)).mp hle
  refine ⟨r, v, hr_pos, hv_pos, ?_⟩
  by_contra hne
  have hdiff_ex : ∃ i₀, r * v i₀ < (A *ᵥ v) i₀ := by
    by_contra h
    push Not at h
    apply hne
    ext i
    exact le_antisymm (h i) (hr_le i)
  obtain ⟨i₀, hi₀⟩ := hdiff_ex
  have hcomm : B * A = A * B :=
    (Commute.pow_left (Commute.add_left (Commute.one_left A) (Commute.refl A)) N).eq
  have hBdiff : ∀ i, 0 < (B *ᵥ (A *ᵥ v - r • v)) i := by
    intro i
    have hterm : 0 < B i i₀ * ((A *ᵥ v) i₀ - r * v i₀) :=
      mul_pos (hB_pos i i₀) (sub_pos.mpr hi₀)
    have hle : B i i₀ * ((A *ᵥ v) i₀ - r * v i₀) ≤ ∑ j, B i j * ((A *ᵥ v) j - r * v j) :=
      Finset.single_le_sum (fun j _ =>
        mul_nonneg (le_of_lt (hB_pos i j)) (sub_nonneg.mpr (hr_le j))) (Finset.mem_univ i₀)
    simpa [Matrix.mulVec, dotProduct] using lt_of_lt_of_le hterm hle
  have hABv : ∀ i, r * (B *ᵥ v) i < (A *ᵥ (B *ᵥ v)) i := by
    intro i
    have h := hBdiff i
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul] at h
    simpa using sub_pos.mp h
  let w' : ι → ℝ := φ v
  have hw'_mem : w' ∈ K := ⟨v, hv_mem, rfl⟩
  have hs_pos : 0 < ∑ i, (B *ᵥ v) i := hBsum_pos v hv_mem
  have hr_lt_w' : r < f w' := by
    change r < Finset.univ.inf' Finset.univ_nonempty fun i => (A *ᵥ w') i / w' i
    rw [Finset.lt_inf'_iff]
    intro i _
    have hw'i_pos : 0 < w' i := (hK_prop w' hw'_mem).2 i
    rw [lt_div_iff₀ hw'i_pos]
    have hscale : r * w' i < (A *ᵥ w') i := by
      dsimp [w', φ]
      rw [Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left (hABv i) (inv_pos.mpr hs_pos)
    exact hscale
  exact not_lt_of_ge (hv_max hw'_mem) hr_lt_w'
lemma dotProduct_mulVec_transpose (A : Matrix ι ι ℝ) (w x : ι → ℝ) :
    w ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ w) ⬝ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring
lemma pow_one_add_mulVec_of_eigen [DecidableEq ι] {A : Matrix ι ι ℝ} {r : ℝ} {x : ι → ℝ}
    (hx : A *ᵥ x = r • x) (N : ℕ) : ((1 + A) ^ N) *ᵥ x = (1 + r) ^ N • x := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hx,
      Matrix.mulVec_add, Matrix.mulVec_smul, ih, smul_smul, ← add_smul]
    congr 1
    ring
theorem perron_frobenius_real [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ∃ (r : ℝ) (v w : ι → ℝ), 0 < r ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      A *ᵥ v = r • v ∧ Aᵀ *ᵥ w = r • w := by
  classical
  obtain ⟨r, v, hr_pos, hv_pos, hv_eq⟩ := perron_frobenius_right hA
  obtain ⟨s, w, hs_pos, hw_pos, hw_eq⟩ := perron_frobenius_right hA.transpose
  have hrs : r = s := by
    have hdot_pos : 0 < w ⬝ᵥ v :=
      Finset.sum_pos (fun i _ => mul_pos (hw_pos i) (hv_pos i)) Finset.univ_nonempty
    have h1 : w ⬝ᵥ (A *ᵥ v) = r * (w ⬝ᵥ v) := by
      rw [hv_eq, dotProduct_smul, smul_eq_mul]
    have h2 : w ⬝ᵥ (A *ᵥ v) = s * (w ⬝ᵥ v) := by
      have hadj : w ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ w) ⬝ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hadj, hw_eq, smul_dotProduct, smul_eq_mul]
    exact mul_right_cancel₀ (ne_of_gt hdot_pos) (h1.symm.trans h2)
  subst hrs
  exact ⟨r, v, w, hr_pos, hv_pos, hw_pos, hv_eq, hw_eq⟩
theorem eigenvalue_eq_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    {r : ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hwA : Aᵀ *ᵥ w = r • w)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0)
    {μ : ℝ} (h : A *ᵥ x = μ • x) : μ = r := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
  have hxj : 0 < x j := lt_of_le_of_ne (hx j) (Ne.symm hj)
  have hdot_pos : 0 < w ⬝ᵥ x :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hx i))
      ⟨j, Finset.mem_univ j, mul_pos (hw j) hxj⟩
  have h1 : w ⬝ᵥ (A *ᵥ x) = μ * (w ⬝ᵥ x) := by
    rw [h, dotProduct_smul, smul_eq_mul]
  have h2 : w ⬝ᵥ (A *ᵥ x) = r * (w ⬝ᵥ x) := by
    rw [dotProduct_mulVec_transpose, hwA, smul_dotProduct, smul_eq_mul]
  exact mul_right_cancel₀ (ne_of_gt hdot_pos) (h1.symm.trans h2)
theorem norm_eigenvalue_le [Nonempty ι] {A : Matrix ι ι ℝ}
    {r : ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hwA : Aᵀ *ᵥ w = r • w)
    (hnn : ∀ i j, 0 ≤ A i j) {μ : ℂ} {z : ι → ℂ} (hz : z ≠ 0)
    (h : (A.map (algebraMap ℝ ℂ)) *ᵥ z = μ • z) : ‖μ‖ ≤ r := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, ∀ i, u i = ‖z i‖ := ⟨fun i => ‖z i‖, fun _ => rfl⟩
  have hu_nn : ∀ i, 0 ≤ u i := fun i => by rw [hu]; exact norm_nonneg _
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have hj' : z j ≠ 0 := hj
  have huj : 0 < u j := by rw [hu]; exact norm_pos_iff.mpr hj'
  have hnorm : ∀ a : ℝ, ‖algebraMap ℝ ℂ a‖ = |a| := fun a => by
    simp [Real.norm_eq_abs]
  -- pointwise: ‖μ‖ * u i ≤ (A u) i
  have hkey : ∀ i, ‖μ‖ * u i ≤ (A *ᵥ u) i := by
    intro i
    have hsum : μ * z i = ∑ k, algebraMap ℝ ℂ (A i k) * z k := by
      have := congrFun h i
      simpa [Matrix.mulVec, dotProduct] using this.symm
    calc ‖μ‖ * u i = ‖μ * z i‖ := by rw [norm_mul, hu]
      _ = ‖∑ k, algebraMap ℝ ℂ (A i k) * z k‖ := by rw [hsum]
      _ ≤ ∑ k, ‖algebraMap ℝ ℂ (A i k) * z k‖ := norm_sum_le _ _
      _ = ∑ k, A i k * u k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, hnorm, abs_of_nonneg (hnn i k), hu]
      _ = (A *ᵥ u) i := by simp [Matrix.mulVec, dotProduct]
  have hdot_pos : 0 < w ⬝ᵥ u :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hu_nn i))
      ⟨j, Finset.mem_univ j, mul_pos (hw j) huj⟩
  have h1 : ‖μ‖ * (w ⬝ᵥ u) ≤ w ⬝ᵥ (A *ᵥ u) := by
    calc ‖μ‖ * (w ⬝ᵥ u) = ∑ i, w i * (‖μ‖ * u i) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, w i * (A *ᵥ u) i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hkey i) (hw i).le
      _ = w ⬝ᵥ (A *ᵥ u) := rfl
  have h2 : w ⬝ᵥ (A *ᵥ u) = r * (w ⬝ᵥ u) := by
    rw [dotProduct_mulVec_transpose, hwA, smul_dotProduct, smul_eq_mul]
  rw [h2] at h1
  exact le_of_mul_le_mul_right h1 hdot_pos
theorem eigenvector_unique {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v)
    {u : ι → ℝ} (hu : A *ᵥ u = r • u) : ∃ c : ℝ, u = c • v := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, funext fun i => isEmptyElim i⟩
  obtain ⟨N, hB_pos⟩ := exists_pos_pow_one_add hA
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (fun i => u i / v i) Finset.univ_nonempty
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = u i₀ / v i₀ := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ι → ℝ, x = u - c • v := ⟨_, rfl⟩
  have hx_apply : ∀ i, x i = u i - c * v i := by
    intro i
    rw [hxdef]
    simp
  have hx_nn : ∀ i, 0 ≤ x i := by
    intro i
    have h1 : c ≤ u i / v i := by
      rw [hc]
      exact hi₀ i (Finset.mem_univ i)
    have h2 : c * v i ≤ u i := (le_div_iff₀ (hv i)).mp h1
    rw [hx_apply]
    linarith
  have hx0 : x i₀ = 0 := by
    have hne : v i₀ ≠ 0 := (hv i₀).ne'
    have : c * v i₀ = u i₀ := by
      rw [hc]
      field_simp
    rw [hx_apply]
    linarith
  have hxe : A *ᵥ x = r • x := by
    rw [hxdef, Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hAv, smul_sub, smul_comm c r v]
  by_contra hne
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hne
    funext i
    have h1 : u i - c * v i = 0 := by
      rw [← hx_apply i, h0]
      rfl
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx_ne
  have hj' : x j ≠ 0 := hj
  have hxj : 0 < x j := lt_of_le_of_ne (hx_nn j) hj'.symm
  have hBx : 0 < (((1 + A) ^ N) *ᵥ x) i₀ := by
    have hterm : 0 < ((1 + A) ^ N) i₀ j * x j := mul_pos (hB_pos i₀ j) hxj
    have hle : ((1 + A) ^ N) i₀ j * x j ≤ ∑ k, ((1 + A) ^ N) i₀ k * x k :=
      Finset.single_le_sum (f := fun k => ((1 + A) ^ N) i₀ k * x k)
        (fun k _ => mul_nonneg (hB_pos i₀ k).le (hx_nn k)) (Finset.mem_univ j)
    simpa [Matrix.mulVec, dotProduct] using lt_of_lt_of_le hterm hle
  rw [pow_one_add_mulVec_of_eigen hxe N] at hBx
  simp [hx0] at hBx
theorem generalized_eigenvector_unique [Nonempty ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {r : ℝ} {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = r • v) (hwA : Aᵀ *ᵥ w = r • w) :
    ∀ (k : ℕ) (x : ι → ℝ), ((A - r • (1 : Matrix ι ι ℝ)) ^ k) *ᵥ x = 0 →
      ∃ c : ℝ, x = c • v := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨0, by simpa using hx⟩
  | succ k ih =>
    intro x hx
    have hx' : ((A - r • (1 : Matrix ι ι ℝ)) ^ k) *ᵥ
        ((A - r • (1 : Matrix ι ι ℝ)) *ᵥ x) = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_succ]
      exact hx
    obtain ⟨c, hc⟩ := ih _ hx'
    have hxe : A *ᵥ x - r • x = c • v := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hc
    have hc0 : c = 0 := by
      have h1 : w ⬝ᵥ (A *ᵥ x - r • x) = 0 := by
        rw [dotProduct_sub, dotProduct_mulVec_transpose, hwA, smul_dotProduct,
          dotProduct_smul, sub_self]
      rw [hxe, dotProduct_smul, smul_eq_mul] at h1
      have hdot_pos : 0 < w ⬝ᵥ v :=
        Finset.sum_pos (fun i _ => mul_pos (hw i) (hv i)) Finset.univ_nonempty
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hdot_pos.ne'
    subst hc0
    have hxe0 : A *ᵥ x = r • x := by
      rw [zero_smul] at hxe
      exact sub_eq_zero.mp hxe
    exact eigenvector_unique hA hv hAv hxe0

/- The full conclusion of Perron–Frobenius for a real matrix. -/
def HasPerronFrobenius [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ (r : ℝ) (v w : ι → ℝ), 0 < r ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
    A *ᵥ v = r • v ∧ Aᵀ *ᵥ w = r • w ∧
    -- r bounds the modulus of every complex eigenvalue
    (∀ (μ : ℂ) (z : ι → ℂ), z ≠ 0 →
      (A.map (algebraMap ℝ ℂ)) *ᵥ z = μ • z → ‖μ‖ ≤ r) ∧
    -- only r has a nonnegative eigenvector
    (∀ (x : ι → ℝ) (μ : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 → A *ᵥ x = μ • x → μ = r) ∧
    -- geometric simplicity
    (∀ u : ι → ℝ, A *ᵥ u = r • u → ∃ c : ℝ, u = c • v) ∧
    -- algebraic simplicity
    (∀ (k : ℕ) (x : ι → ℝ), ((A - r • (1 : Matrix ι ι ℝ)) ^ k) *ᵥ x = 0 →
      ∃ c : ℝ, x = c • v)
theorem perron_frobenius [Nonempty ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) : HasPerronFrobenius A := by
  unfold HasPerronFrobenius
  obtain ⟨r, v, w, hr, hv, hw, hAv, hwA⟩ := perron_frobenius_real hA
  refine ⟨r, v, w, hr, hv, hw, hAv, hwA, ?_, ?_, ?_, ?_⟩
  · intro μ z hz h
    exact norm_eigenvalue_le hw hwA hA.nonneg hz h
  · intro x μ hx hx0 h
    exact eigenvalue_eq_of_nonneg hw hwA hx hx0 h
  · intro u hu
    exact eigenvector_unique hA hv hAv hu
  · exact generalized_eigenvector_unique hA hv hw hAv hwA

/- ℕ-valued matrices. -/
theorem perron_frobenius_nat [Nonempty ι] [DecidableEq ι] (A : Matrix ι ι ℕ)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    HasPerronFrobenius (A.map (Nat.cast : ℕ → ℝ)) :=
  perron_frobenius hA
