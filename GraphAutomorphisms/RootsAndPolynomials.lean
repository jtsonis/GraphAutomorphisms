import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

open Polynomial Real

/-!
# Rose Theorem: Roots and Polynomials

Real-analytic and polynomial lemmas for the Rose theorem (`n ≥ 3`):
- Existence of the Perron root `λ_n > 1` solving `x^n - x - 1 = 0`.
- Strict monotonicity / root dominance for `x^n - x^k - 1 = 0` (`1 ≤ k < n`, `x > 1`).
- Upper bound `λ_n ≤ 3^(1/n)` for `n ≥ 3`.
-/

namespace RoseRoots

/- The rose polynomial `x^n - x - 1` over `ℝ`. -/
noncomputable def rosePoly (n : ℕ) : ℝ[X] :=
  X ^ n - X - 1

/- Evaluation of `rosePoly n` at `x : ℝ`. -/
lemma rosePoly_eval (n : ℕ) (x : ℝ) :
    (rosePoly n).eval x = x ^ n - x - 1 := by
  simp [rosePoly]

/- For `n ≥ 3`, `x^n - x - 1` changes sign between `1` and `2`. -/
lemma rosePoly_sign_one_two {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) ^ n - 1 - 1 < 0 ∧ 0 < (2 : ℝ) ^ n - 2 - 1 := by
  refine ⟨by norm_num, ?_⟩
  have h2n : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hn
  linarith

lemma exists_rose_root (n : ℕ) (hn : 3 ≤ n) :
    ∃ r : ℝ, 1 < r ∧ r ^ n - r - 1 = 0 := by
  obtain ⟨h1, h2⟩ := rosePoly_sign_one_two hn
  have hcont : ContinuousOn (fun x : ℝ => x ^ n - x - 1) (Set.Icc 1 2) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ (fun x : ℝ => x ^ n - x - 1) '' Set.Ioo 1 2 :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont
      (Set.mem_Ioo.mpr ⟨h1, h2⟩)
  rcases hmem with ⟨r, hr, hzero⟩
  simp only [Set.mem_Ioo] at hr
  exact ⟨r, hr.1, hzero⟩

/- Perron root `λ_n > 1` of `x^n - x - 1 = 0` for `n ≥ 3`. -/
noncomputable def rosePerronRoot (n : ℕ) (hn : 3 ≤ n) : ℝ :=
  Classical.choose (exists_rose_root n hn)

/- Characterization of `rosePerronRoot n hn`: it lies strictly above `1` and
satisfies `λ_n^n - λ_n - 1 = 0`. -/
lemma rose_matrix_perron_root (n : ℕ) (hn : 3 ≤ n) :
    1 < rosePerronRoot n hn ∧
      (rosePerronRoot n hn) ^ n -
        rosePerronRoot n hn - 1 = 0 :=
  Classical.choose_spec (exists_rose_root n hn)

/- For `n ≥ 3`, `t ↦ t^n - t` is strictly increasing on `[1, ∞)`. -/
lemma strictMonoOn_pow_sub_id {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (fun t : ℝ => t ^ n - t) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (by fun_prop) ?_
  intro t ht
  simp only [interior_Ici, Set.mem_Ioi] at ht
  have hderiv :
      deriv (fun u : ℝ => u ^ n - u) t = (n : ℝ) * t ^ (n - 1) - 1 := by
    simp
  rw [hderiv]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hpow1 : (1 : ℝ) ≤ t ^ (n - 1) :=
    one_le_pow₀ (le_of_lt ht)
  nlinarith

/- Root dominance: if `1 ≤ k < n`, `n ≥ 3`, `x > 1`, and `x^n - x^k - 1 = 0`,
then `rosePerronRoot n hn ≤ x`. -/
lemma rose_root_minimal {n k : ℕ} (hn : 3 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k < n)
    {x : ℝ} (hx : 1 < x)
    (hpoly : x ^ n - x ^ k - 1 = 0) :
    rosePerronRoot n hn ≤ x := by
  obtain ⟨hroot_gt, hroot_eq⟩ := rose_matrix_perron_root n hn
  have hxk : x ≤ x ^ k :=
    le_self_pow₀ (le_of_lt hx) (Nat.ne_of_gt hk1)
  have hx_nonneg : 1 ≤ x ^ n - x := by
    linarith
  by_contra! hlt
  have hmono :
      x ^ n - x < (rosePerronRoot n hn) ^ n - rosePerronRoot n hn :=
    strictMonoOn_pow_sub_id hn (le_of_lt hx) (le_of_lt hroot_gt) hlt
  linarith

lemma rose_lt_two {n : ℕ} (hn : 3 ≤ n) : rosePerronRoot n hn < 2 := by
  obtain ⟨hroot_gt, hroot_eq⟩ := rose_matrix_perron_root n hn
  by_contra h
  have htwo : 2 ≤ rosePerronRoot n hn := le_of_not_gt h
  have hpow :
      (rosePerronRoot n hn) ^ 3 ≤ (rosePerronRoot n hn) ^ n :=
    pow_le_pow_right₀ (le_of_lt hroot_gt) hn
  have hsq : 0 ≤ (rosePerronRoot n hn) ^ 2 - 4 := by
    calc
      0 ≤ (rosePerronRoot n hn - 2) * (rosePerronRoot n hn + 2) :=
        mul_nonneg (by linarith) (by linarith)
      _ = (rosePerronRoot n hn) ^ 2 - 4 := by ring
  have hcub : 0 ≤ (rosePerronRoot n hn) ^ 3 - 4 * rosePerronRoot n hn := by
    calc
      0 ≤ rosePerronRoot n hn * ((rosePerronRoot n hn) ^ 2 - 4) :=
        mul_nonneg (by linarith) hsq
      _ = (rosePerronRoot n hn) ^ 3 - 4 * rosePerronRoot n hn := by ring
  nlinarith

/- Root-3 bound: for `n ≥ 3`, `rosePerronRoot n hn ≤ 3^(1/n)`. -/
lemma rose_lambda_le_rpow_three {n : ℕ} (hn : 3 ≤ n) :
    rosePerronRoot n hn ≤ (3 : ℝ) ^ (1 / (n : ℝ)) := by
  obtain ⟨hroot_gt, hroot_eq⟩ := rose_matrix_perron_root n hn
  have hroot_pos : 0 < rosePerronRoot n hn := by
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 3) hn
  have hroot_lt_two := rose_lt_two hn
  have hroot_pow : (rosePerronRoot n hn) ^ n = rosePerronRoot n hn + 1 := by
    linarith
  have hroot_le_three : (rosePerronRoot n hn) ^ n ≤ 3 := by
    rw [hroot_pow]
    linarith
  rw [← Real.rpow_le_rpow_iff (le_of_lt hroot_pos) (by positivity) hn_pos,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      one_div_mul_cancel (ne_of_gt hn_pos),
      Real.rpow_one,
      Real.rpow_natCast]
  exact hroot_le_three

end RoseRoots
