import PerronFrobenius
import HamSongLemma
import Irreducible
import TrainTrack
import MidasConjecture
import RootsAndPolynomials

open Matrix

/-!
# Onion Theorem (Lean 4)

The `n`-onion is the graph with two vertices and `n` edges `e₀, …, eₙ₋₁`, each joining the two
vertices (its fundamental group is free of rank `n - 1`). For `n ≥ 3`, the minimum Perron root of a
valid expanding transition matrix on the `n`-onion is `μ_n`, the unique positive real root of
`x^n - 2x - 1` (for odd `n`, `-1` is a root as well).

Conventions are those of `RoseTheorem.lean`: `M i j` is the number of times the image of `e_i`
crosses `e_j` (row convention), and entries are in `ℕ`.

Results used from the project:
* `Irreducible`  : `perronRoot`, `perronRoot_spec`, `perronRoot_unique`, `perronRoot_congr`,
                   `isIrreducible_nat_iff`, `pos_pow_add`
* `HamSongLemma` : `Ham_Song`, `matrixEntrySum`, `outDeg`, `pos_pow_succ`
* `TrainTrack`   : `Graph`, `GraphMap`, `GraphMap.cycles_surjOn`, `Graph.signedVec_bound`
* `MidasConjecture` : `MidasConjecture`, `MidasConjectureMatrix`, `IsTrainTrackTransition`,
                   `midasConjectureMatrix_of_midasConjecture`
(`TrainTrack` and `MidasConjecture` are used only in the final section, on train track maps.)

Outline (`ρ` := Perron root of `M`, `K := ∑ i, outDeg M i / 2`). Every row sum is odd, so
`entrySum M = n + 2K` (`entrySum_eq`), and
* `exists_outDeg_ne_one`    : `K ≠ 0` (otherwise all row sums are `1`, so `ρ = 1`)
* `onion_large_entry_bound` : `K ≥ 2`, i.e. `n + 4 ≤ entrySum M`, gives `μ_n ≤ ρ`
                              (Ham–Song: `ρ^n ≥ 5 > 2μ_n + 1 = μ_n^n`)
* `entrySum_classification` : `K = 1` gives `2ρ + 1 ≤ ρ^n`, hence `μ_n ≤ ρ` (`onion_root_minimal`)
* `candidate_*`             : `e₀ ↦ e₁ ↦ ⋯ ↦ eₙ₋₁ ↦ e₁ ē₀ e₁` is valid and attains `μ_n`
* `onion_theorem`           : the minimum is attained and equals `μ_n`
* `TrainTrack.midas_onion`  : the same for honest train track maps of the onion graph
* `TrainTrack.midasMatrix_onion` : the same for train track transition matrices

## What changes compared with the rose

If `K = 1`, one row `b` has sum `3` and the other rows are permutation rows. As for the rose, the
determinant of the abelianization picks out a column `c` with `|A b c| = 1`, so `M b c` is odd.
For the rose `M b c ≤ 2`, which forced `M b c = 1`. Here `M b c ≤ 3`, and the field `reduced`
(edge images of a train track map are reduced paths) gives `M b c ≤ 2`, hence `M b c = 1`. The
excluded value `M b c = 3` would be the row of `eₙ₋₁ ↦ e₀ ē₀ e₀`, which backtracks, so it is not the
transition matrix of any train track map.
-/

namespace OnionTheorem

/-! ## The onion polynomial `x^n - 2x - 1` -/

section Roots

/-- For `1 ≤ x ≤ y`, `n (y - x) ≤ y^n - x^n`. -/
lemma nat_mul_sub_le_pow_sub {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    (n : ℝ) * (y - x) ≤ y ^ n - x ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ y ^ m := one_le_pow₀ (hx.trans hxy)
    have h2 : x ^ m ≤ y ^ m := pow_le_pow_left₀ (by linarith) hxy m
    have hsplit : y ^ (m + 1) - x ^ (m + 1) = y ^ m * (y - x) + x * (y ^ m - x ^ m) := by ring
    rw [hsplit]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hxy),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h2)]

/-- Comparison of roots: a root `x` of `x^n = 2x + 1` lies below every `y ≥ 1` with
`2y + 1 ≤ y^n` (for `n ≥ 3`, `t ↦ t^n - 2t` is strictly increasing on `[1, ∞)`). -/
lemma onion_root_le {n : ℕ} (hn : 3 ≤ n) {x y : ℝ} (hxeq : x ^ n = 2 * x + 1)
    (hy : 1 ≤ y) (hyge : 2 * y + 1 ≤ y ^ n) : x ≤ y := by
  by_contra hlt
  have hyx : y < x := not_le.mp hlt
  have h := nat_mul_sub_le_pow_sub hy hyx.le n
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hyx.le)]

/-- For `n ≥ 3`, `x^n - 2x - 1` changes sign between `1` and `2`. -/
lemma onion_poly_sign {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) ^ n - 2 * 1 - 1 < 0 ∧ 0 < (2 : ℝ) ^ n - 2 * 2 - 1 := by
  refine ⟨by norm_num, ?_⟩
  have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  linarith

lemma exists_onion_root (n : ℕ) (hn : 3 ≤ n) :
    ∃ r : ℝ, 1 < r ∧ r ^ n - 2 * r - 1 = 0 := by
  obtain ⟨h1, h2⟩ := onion_poly_sign hn
  have hcont : ContinuousOn (fun x : ℝ => x ^ n - 2 * x - 1) (Set.Icc 1 2) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ (fun x : ℝ => x ^ n - 2 * x - 1) '' Set.Ioo 1 2 :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont (Set.mem_Ioo.mpr ⟨h1, h2⟩)
  obtain ⟨r, hr, hzero⟩ := hmem
  exact ⟨r, hr.1, hzero⟩

/-- `μ_n`, the real root `> 1` of `x^n - 2x - 1` (`n ≥ 3`). -/
noncomputable def onionPerronRoot (n : ℕ) (hn : 3 ≤ n) : ℝ :=
  Classical.choose (exists_onion_root n hn)

lemma onionPerronRoot_spec (n : ℕ) (hn : 3 ≤ n) :
    1 < onionPerronRoot n hn ∧
      (onionPerronRoot n hn) ^ n - 2 * onionPerronRoot n hn - 1 = 0 :=
  Classical.choose_spec (exists_onion_root n hn)

lemma onionPerronRoot_pow {n : ℕ} (hn : 3 ≤ n) :
    (onionPerronRoot n hn) ^ n = 2 * onionPerronRoot n hn + 1 := by
  linarith [(onionPerronRoot_spec n hn).2]

/-- Root dominance: `μ_n ≤ x` whenever `x ≥ 1` and `2x + 1 ≤ x^n`. -/
lemma onion_root_minimal {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 ≤ x) (h : 2 * x + 1 ≤ x ^ n) :
    onionPerronRoot n hn ≤ x :=
  onion_root_le hn (onionPerronRoot_pow hn) hx h

/-- `μ_n` is the only positive real root of `x^n - 2x - 1`. -/
lemma onionPerronRoot_unique {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x)
    (h : x ^ n - 2 * x - 1 = 0) : x = onionPerronRoot n hn := by
  have hx1 : 1 ≤ x := by
    by_contra hlt
    have hle : x ^ n ≤ 1 := pow_le_one₀ hx.le (not_le.mp hlt).le
    linarith
  have hxeq : x ^ n = 2 * x + 1 := by linarith
  exact le_antisymm
    (onion_root_le hn hxeq (onionPerronRoot_spec n hn).1.le (onionPerronRoot_pow hn).ge)
    (onion_root_minimal hn hx1 hxeq.ge)

lemma onion_lt_two {n : ℕ} (hn : 3 ≤ n) : onionPerronRoot n hn < 2 := by
  obtain ⟨hgt, -⟩ := onionPerronRoot_spec n hn
  have hpow := onionPerronRoot_pow hn
  by_contra h
  have h2 : 2 ≤ onionPerronRoot n hn := not_lt.mp h
  have h3 : onionPerronRoot n hn ^ 3 ≤ onionPerronRoot n hn ^ n :=
    pow_le_pow_right₀ hgt.le hn
  have hsq : 0 ≤ onionPerronRoot n hn ^ 2 - 4 := by
    calc 0 ≤ (onionPerronRoot n hn - 2) * (onionPerronRoot n hn + 2) :=
          mul_nonneg (by linarith) (by linarith)
      _ = onionPerronRoot n hn ^ 2 - 4 := by ring
  have hcub : 0 ≤ onionPerronRoot n hn ^ 3 - 4 * onionPerronRoot n hn := by
    calc 0 ≤ onionPerronRoot n hn * (onionPerronRoot n hn ^ 2 - 4) :=
          mul_nonneg (by linarith) hsq
      _ = onionPerronRoot n hn ^ 3 - 4 * onionPerronRoot n hn := by ring
  linarith

end Roots

/-! ## Valid transition matrices on the onion -/

/-- Conditions satisfied by the transition matrix of every irreducible expanding train track map on
the `n`-onion whose vertex map does not collapse the two vertices
(`TrainTrack.onion_isValid_of_homotopyEquiv`).

The first three fields are those of `RoseTheorem.IsValidRoseTransition`: irreducibility, expansion,
and an integer matrix `A` (the induced chain map: `A i j` is the signed number of times the image of
`e_i` crosses `e_j`) with `det A = ±1`, `|A i j| ≤ M i j` and `M i j ≡ A i j (mod 2)`. On the onion,
`A` restricts to an automorphism of the cycle space `{c | ∑ j, c j = 0}`, and all its row sums are
the same `±1`, so it acts by `±1` on the quotient `ℤ`; hence `det A = ±1` here as well.

The onion adds two fields:
* `odd_outDeg`: the vertex map fixes or swaps the two vertices, so every edge goes to an edge path
  joining the two vertices, and such a path has odd length.
* `reduced`: edge images are reduced edge paths. Consecutive letters of a path in the onion cross
  their edges in opposite directions, so a path backtracks exactly when it uses the same edge twice
  in a row. A reduced path of length `L` therefore uses each edge at most `⌈L / 2⌉` times. -/
structure IsValidOnionTransition (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℕ) : Prop where
  irreducible : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible
  expanding : 1 < perronRoot M irreducible
  abelianization :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, IsUnit A.det ∧
      ∀ i j, |A i j| ≤ (M i j : ℤ) ∧ Even ((M i j : ℤ) - |A i j|)
  odd_outDeg : ∀ i, Odd (outDeg M i)
  reduced : ∀ i j, 2 * M i j ≤ outDeg M i + 1

section Lower

variable {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℕ}

lemma sum_two_le {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) (a b : α) (hab : a ≠ b) :
    f a + f b ≤ ∑ x, f x := by
  rw [← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

lemma exists_one_of_sum_one {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ)
    (hsum : ∑ a, f a = 1) : ∃ c, f c = 1 ∧ ∀ j, j ≠ c → f j = 0 := by
  have hex : ∃ c, f c ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun c _ => h c] at hsum
    exact zero_ne_one hsum
  obtain ⟨c, hc⟩ := hex
  have hle : f c ≤ ∑ a, f a :=
    Finset.single_le_sum (fun a _ => Nat.zero_le (f a)) (Finset.mem_univ c)
  refine ⟨c, by omega, fun j hj => ?_⟩
  have := sum_two_le f c j (Ne.symm hj)
  omega

/-- Every row sum is `2 * (outDeg M i / 2) + 1`. -/
lemma outDeg_eq_two_mul_add_one (hM : IsValidOnionTransition n M) (i : Fin n) :
    outDeg M i = 2 * (outDeg M i / 2) + 1 := by
  obtain ⟨k, hk⟩ := hM.odd_outDeg i
  omega

/-- Odd row sums: `entrySum M = n + 2K` with `K = ∑ i, outDeg M i / 2`. -/
lemma entrySum_eq (hM : IsValidOnionTransition n M) :
    matrixEntrySum M = n + 2 * ∑ i, outDeg M i / 2 := by
  have hdef : matrixEntrySum M = ∑ i, outDeg M i := rfl
  have h : ∑ i, outDeg M i = ∑ i, (2 * (outDeg M i / 2) + 1) :=
    Finset.sum_congr rfl fun i _ => outDeg_eq_two_mul_add_one hM i
  rw [hdef, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Some row sum is not `1`: otherwise the all-ones vector is a Perron vector and `ρ = 1`. -/
lemma exists_outDeg_ne_one (hM : IsValidOnionTransition n M) : ∃ i, outDeg M i ≠ 1 := by
  by_contra h
  push Not at h
  have heig : (M.map (Nat.cast : ℕ → ℝ)) *ᵥ (fun _ => (1 : ℝ)) =
      (1 : ℝ) • (fun _ => (1 : ℝ)) := by
    funext i
    have h' : ((∑ j, M i j : ℕ) : ℝ) = 1 := by
      rw [show ∑ j, M i j = 1 from h i, Nat.cast_one]
    have h'' : ∑ j, (M i j : ℝ) = 1 := by exact_mod_cast h'
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using h''
  have hne0 : (fun _ : Fin n => (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  have h1 := perronRoot_unique M hM.irreducible _ _ (fun _ => zero_le_one) hne0 heig
  linarith [hM.expanding]

lemma half_sum_ne_zero (hM : IsValidOnionTransition n M) : ∑ i, outDeg M i / 2 ≠ 0 := by
  intro hK
  obtain ⟨i, hi⟩ := exists_outDeg_ne_one hM
  have h1 := outDeg_eq_two_mul_add_one hM i
  have h2 : outDeg M i / 2 = 0 := (Finset.sum_eq_zero_iff.mp hK) i (Finset.mem_univ i)
  omega

/-- A valid matrix has entry sum at least `n + 2`. -/
lemma two_add_le_entrySum (hM : IsValidOnionTransition n M) : n + 2 ≤ matrixEntrySum M := by
  have := entrySum_eq hM
  have := half_sum_ne_zero hM
  omega

/-- If every row sum is at least `k`, the Perron root is at least `k`. -/
lemma le_perronRoot_of_le_outDeg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (k : ℕ)
    (h : ∀ i, k ≤ outDeg A i) : (k : ℝ) ≤ perronRoot A hA := by
  obtain ⟨v, -, -, hvpos, -, hAv, -⟩ := perronRoot_spec A hA
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  have hrow : ∑ j, (A p j : ℝ) * v j = perronRoot A hA * v p := by
    have := congrFun hAv p
    simpa [Matrix.mulVec, dotProduct] using this
  have hk : (k : ℝ) ≤ ∑ j, (A p j : ℝ) := by
    have := h p
    unfold outDeg at this
    exact_mod_cast this
  have hvp := hvpos p
  have h2 : (k : ℝ) * v p ≤ perronRoot A hA * v p := by
    calc (k : ℝ) * v p ≤ (∑ j, (A p j : ℝ)) * v p := mul_le_mul_of_nonneg_right hk hvp.le
      _ = ∑ j, (A p j : ℝ) * v p := Finset.sum_mul _ _ _
      _ ≤ ∑ j, (A p j : ℝ) * v j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hp j (Finset.mem_univ j)) (Nat.cast_nonneg _)
      _ = perronRoot A hA * v p := hrow
  exact le_of_mul_le_mul_right h2 hvp

/-- Large entry sum case (`K ≥ 2`). -/
lemma onion_large_entry_bound (hn : 3 ≤ n) (hM : IsValidOnionTransition n M)
    (hsum : n + 4 ≤ matrixEntrySum M) :
    onionPerronRoot n hn ≤ perronRoot M hM.irreducible := by
  have hpow := onionPerronRoot_pow hn
  have hlt2 := onion_lt_two hn
  have hHS : (matrixEntrySum M : ℝ) - ((n : ℝ) - 1) ≤ (perronRoot M hM.irreducible) ^ n := by
    have h := Ham_Song M hM.irreducible
    rw [Fintype.card_fin] at h
    exact h
  have hsum' : (n : ℝ) + 4 ≤ (matrixEntrySum M : ℝ) := by exact_mod_cast hsum
  have h5 : (5 : ℝ) ≤ (perronRoot M hM.irreducible) ^ n := by linarith
  have hρnn : 0 ≤ perronRoot M hM.irreducible := by linarith [hM.expanding]
  by_contra hlt
  have hp : (perronRoot M hM.irreducible) ^ n ≤ (onionPerronRoot n hn) ^ n :=
    pow_le_pow_left₀ hρnn (not_le.mp hlt).le n
  linarith

/-- The case `K = 1`: one row has sum `3`, every other row is a permutation row, and
`2ρ + 1 ≤ ρ^n`. -/
lemma entrySum_classification (hn : 3 ≤ n) (hM : IsValidOnionTransition n M)
    (hK : ∑ i, outDeg M i / 2 = 1) :
    2 * perronRoot M hM.irreducible + 1 ≤ perronRoot M hM.irreducible ^ n := by
  classical
  let ρ : ℝ := perronRoot M hM.irreducible
  have hρ1 : 1 < ρ := hM.expanding
  obtain ⟨v, -, -, hvpos, -, hMv0, -⟩ := perronRoot_spec M hM.irreducible
  have hMv : (M.map (Nat.cast : ℕ → ℝ)) *ᵥ v = ρ • v := hMv0
  have hrowvec (i : Fin n) : (∑ j : Fin n, (M i j : ℝ) * v j) = ρ * v i := by
    have hi := congrFun hMv i
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] using hi

  /- The row `b` with sum `3`; all other rows have sum `1`. -/
  obtain ⟨b, hbK0, hKzero0⟩ := exists_one_of_sum_one (fun i => outDeg M i / 2) hK
  have hbK : outDeg M b / 2 = 1 := hbK0
  have hKzero : ∀ i, i ≠ b → outDeg M i / 2 = 0 := hKzero0
  have hbdeg : outDeg M b = 3 := by
    have := outDeg_eq_two_mul_add_one hM b
    omega
  have hrowdeg : ∀ i : Fin n, i ≠ b → outDeg M i = 1 := by
    intro i hi
    have h1 := outDeg_eq_two_mul_add_one hM i
    have h2 := hKzero i hi
    omega

  /- The determinant of the abelianization, exactly as for the rose: a permutation `σ` with
  `A i (σ i) ≠ 0` for all `i`, rows `i ≠ b` equal to `e_{σ i}`, and `|A b (σ b)| = 1`. -/
  obtain ⟨A, hAunit, hAentry⟩ := hM.abelianization
  have hdetFormula :
      A.det = ∑ π : Equiv.Perm (Fin n),
        (↑↑(Equiv.Perm.sign π) : ℤ) * ∏ i : Fin n, A i (π i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp [Matrix.transpose_apply]
  have hdetNZ : A.det ≠ 0 := by
    rcases Int.isUnit_iff.mp hAunit with h | h <;> simp [h]
  obtain ⟨σ, hterm⟩ : ∃ σ : Equiv.Perm (Fin n),
      (↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i : Fin n, A i (σ i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hdetNZ (hdetFormula.trans (Finset.sum_eq_zero fun π _ => h π))
  have hprodNZ : (∏ i : Fin n, A i (σ i)) ≠ 0 := by
    intro hz
    apply hterm
    simp [hz]
  have hfactorNZ : ∀ i : Fin n, A i (σ i) ≠ 0 := by
    intro i hi
    exact hprodNZ (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hMsel : ∀ i : Fin n, i ≠ b → M i (σ i) = 1 := by
    intro i hi
    have hposAbs : (0 : ℤ) < |A i (σ i)| := abs_pos.mpr (hfactorNZ i)
    have hposCast : (0 : ℤ) < (M i (σ i) : ℤ) :=
      lt_of_lt_of_le hposAbs (hAentry i (σ i)).1
    have hpos : 0 < M i (σ i) := by exact_mod_cast hposCast
    have hle : M i (σ i) ≤ outDeg M i :=
      Finset.single_le_sum (f := fun j => M i j) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ (σ i))
    rw [hrowdeg i hi] at hle
    omega
  have hMzero : ∀ i : Fin n, i ≠ b → ∀ j : Fin n, j ≠ σ i → M i j = 0 := by
    intro i hi j hj
    have hpair : M i (σ i) + M i j ≤ outDeg M i :=
      sum_two_le (fun x => M i x) (σ i) j (Ne.symm hj)
    rw [hMsel i hi, hrowdeg i hi] at hpair
    omega
  have hAzero : ∀ i : Fin n, i ≠ b → ∀ j : Fin n, j ≠ σ i → A i j = 0 := by
    intro i hi j hj
    have h1 := (hAentry i j).1
    rw [hMzero i hi j hj, Nat.cast_zero] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  have hother : ∀ π : Equiv.Perm (Fin n), π ≠ σ → ∏ i : Fin n, A i (π i) = 0 := by
    intro π hπ
    by_contra hπprod
    have hπfactor : ∀ i : Fin n, A i (π i) ≠ 0 := fun i hi =>
      hπprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hagree : ∀ i : Fin n, i ≠ b → π i = σ i := by
      intro i hi
      by_contra hne
      exact hπfactor i (hAzero i hi (π i) hne)
    apply hπ
    refine Equiv.ext fun i => ?_
    by_cases hi : i = b
    · subst i
      obtain ⟨j, hj⟩ := σ.surjective (π b)
      have hjb : j = b := by
        by_contra hjb
        exact hjb (π.injective ((hagree j hjb).trans hj))
      rw [hjb] at hj
      exact hj.symm
    · exact hagree i hi
  have hdetEq : A.det = (↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i : Fin n, A i (σ i) := by
    rw [hdetFormula]
    exact Finset.sum_eq_single_of_mem σ (Finset.mem_univ σ) (by
      intro π _ hne
      simp [hother π hne])
  have hAabs : ∀ i : Fin n, i ≠ b → |A i (σ i)| = 1 := by
    intro i hi
    have hle : |A i (σ i)| ≤ 1 := by
      have h1 := (hAentry i (σ i)).1
      rw [hMsel i hi, Nat.cast_one] at h1
      exact h1
    have hpos : 0 < |A i (σ i)| := abs_pos.mpr (hfactorNZ i)
    have hge : 1 ≤ |A i (σ i)| := hpos
    exact le_antisymm hle hge
  have hdetAbs : |A.det| = 1 := by
    rcases Int.isUnit_iff.mp hAunit with h | h <;> simp [h]
  have hsignAbs : |(↑↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
    rcases Int.isUnit_iff.mp (Units.isUnit (Equiv.Perm.sign σ)) with h | h <;> simp [h]
  have hprodAbs : |∏ i : Fin n, A i (σ i)| = |A b (σ b)| := by
    rw [Finset.abs_prod,
      ← Finset.mul_prod_erase Finset.univ (fun i => |A i (σ i)|) (Finset.mem_univ b),
      Finset.prod_congr rfl (fun i hi => hAabs i (Finset.ne_of_mem_erase hi)),
      Finset.prod_const_one, mul_one]
  have hbranchAbs : |A b (σ b)| = 1 := by
    have h := congrArg (fun x : ℤ => |x|) hdetEq
    simp only [abs_mul, hsignAbs, one_mul, hprodAbs, hdetAbs] at h
    exact h.symm

  /- New step: `M b c` is odd, and `reduced` gives `M b c ≤ 2`, so `M b c = 1`. -/
  obtain ⟨c, hc⟩ : ∃ c, σ b = c := ⟨_, rfl⟩
  have hMbc : M b c = 1 := by
    rw [← hc]
    have hred := hM.reduced b (σ b)
    rw [hbdeg] at hred
    have hge : (1 : ℤ) ≤ (M b (σ b) : ℤ) := by
      have h := (hAentry b (σ b)).1
      rw [hbranchAbs] at h
      exact h
    have hev : Even ((M b (σ b) : ℤ) - 1) := by
      have h := (hAentry b (σ b)).2
      rw [hbranchAbs] at h
      exact h
    obtain ⟨z, hz⟩ := hev
    have hle : (M b (σ b) : ℤ) ≤ 2 := by exact_mod_cast (show M b (σ b) ≤ 2 by omega)
    have h1 : (M b (σ b) : ℤ) = 1 := by omega
    exact_mod_cast h1

  /- The Perron vector along the permutation rows. -/
  have hstep : ∀ i : Fin n, i ≠ b → v (σ i) = ρ * v i := by
    intro i hi
    have hsumrow : (∑ j : Fin n, (M i j : ℝ) * v j) = v (σ i) := by
      rw [Finset.sum_eq_single (σ i)]
      · simp [hMsel i hi]
      · intro j _ hji
        rw [hMzero i hi j hji]
        simp
      · intro hnot
        exact (hnot (Finset.mem_univ (σ i))).elim
    rw [← hsumrow, hrowvec i]
  have hpre : ∀ j : Fin n, j ≠ c → σ.symm j ≠ b := by
    intro j hj h
    apply hj
    rw [← hc, ← h, Equiv.apply_symm_apply]
  /- `v` is smallest at `c`: any other entry is `ρ > 1` times another entry. -/
  have hmin : ∀ i : Fin n, v c ≤ v i := by
    obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    have hpc : p = c := by
      by_contra hpc
      have h1 := hstep (σ.symm p) (hpre p hpc)
      rw [Equiv.apply_symm_apply] at h1
      have h2 := hp (σ.symm p) (Finset.mem_univ _)
      have h3 := hvpos (σ.symm p)
      nlinarith
    intro i
    rw [← hpc]
    exact hp i (Finset.mem_univ i)
  have hkey : ∀ j : Fin n, j ≠ c → ρ * v c ≤ v j := by
    intro j hj
    have h1 := hstep (σ.symm j) (hpre j hj)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hmin _) (by linarith)
  /- `v b = ρ^(n-1) v c`: compare `∏ v ∘ σ` with `∏ v`. -/
  have hvb : v b = ρ ^ (n - 1) * v c := by
    have hperm : ∏ i, v (σ i) = ∏ i, v i := Equiv.prod_comp σ v
    have hrest : ∏ i ∈ Finset.univ.erase b, v (σ i) =
        ρ ^ (n - 1) * ∏ i ∈ Finset.univ.erase b, v i := by
      rw [Finset.prod_congr rfl (fun i hi => hstep i (Finset.ne_of_mem_erase hi)),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_univ, Fintype.card_fin]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => v (σ i)) (Finset.mem_univ b),
      ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ b), hrest, hc] at hperm
    have hP : 0 < ∏ i ∈ Finset.univ.erase b, v i := Finset.prod_pos fun i _ => hvpos i
    have h2 : (ρ ^ (n - 1) * v c) * ∏ i ∈ Finset.univ.erase b, v i =
        v b * ∏ i ∈ Finset.univ.erase b, v i := by
      rw [← hperm]
      ring
    exact (mul_right_cancel₀ hP.ne' h2).symm

  /- Row `b`: `ρ v b = v c + ∑_{j ≠ c} M b j v j ≥ v c + 2 ρ v c`. -/
  have hsplit : (M b c : ℝ) * v c + ∑ j ∈ Finset.univ.erase c, (M b j : ℝ) * v j =
      ∑ j, (M b j : ℝ) * v j :=
    Finset.add_sum_erase Finset.univ (fun j => (M b j : ℝ) * v j) (Finset.mem_univ c)
  have hcount : ∑ j ∈ Finset.univ.erase c, (M b j : ℝ) = 2 := by
    have h : M b c + ∑ j ∈ Finset.univ.erase c, M b j = ∑ j, M b j :=
      Finset.add_sum_erase Finset.univ (fun j => M b j) (Finset.mem_univ c)
    have h3 : ∑ j, M b j = 3 := hbdeg
    have h' : ∑ j ∈ Finset.univ.erase c, M b j = 2 := by omega
    exact_mod_cast h'
  have hge : 2 * (ρ * v c) ≤ ∑ j ∈ Finset.univ.erase c, (M b j : ℝ) * v j := by
    calc 2 * (ρ * v c) = ∑ j ∈ Finset.univ.erase c, (M b j : ℝ) * (ρ * v c) := by
          rw [← Finset.sum_mul, hcount]
      _ ≤ ∑ j ∈ Finset.univ.erase c, (M b j : ℝ) * v j :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hkey j (Finset.ne_of_mem_erase hj)) (Nat.cast_nonneg _)
  have hρn : ρ ^ n = ρ * ρ ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hvc := hvpos c
  rw [hMbc, Nat.cast_one, one_mul] at hsplit
  have hfinal : (2 * ρ + 1) * v c ≤ ρ ^ n * v c := by
    calc (2 * ρ + 1) * v c = v c + 2 * (ρ * v c) := by ring
      _ ≤ v c + ∑ j ∈ Finset.univ.erase c, (M b j : ℝ) * v j := by linarith
      _ = ρ * v b := by rw [hsplit, hrowvec b]
      _ = ρ ^ n * v c := by rw [hvb, hρn]; ring
  exact le_of_mul_le_mul_right hfinal hvc

/-- No valid matrix on the onion has Perron root below `μ_n`. -/
theorem onion_minimal_perron_root (hn : 3 ≤ n) (hM : IsValidOnionTransition n M) :
    onionPerronRoot n hn ≤ perronRoot M hM.irreducible := by
  have hsum := entrySum_eq hM
  have hK := half_sum_ne_zero hM
  rcases Nat.lt_or_ge (∑ i, outDeg M i / 2) 2 with h | h
  · exact onion_root_minimal hn hM.expanding.le (entrySum_classification hn hM (by omega))
  · exact onion_large_entry_bound hn hM (by omega)

end Lower

/-! ## Chain matrices

`chainMatrix n a b` is the transition matrix of `eᵢ ↦ eᵢ₊₁` (`i < n - 1`) whose last row is
`a e₀ + b e₁`. The candidate is `chainMatrix n 1 2` (`eₙ₋₁ ↦ e₁ ē₀ e₁`). -/

def chainMatrix (n a b : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j =>
    if i.val + 1 = n then (if j.val = 0 then a else if j.val = 1 then b else 0)
    else (if j.val = i.val + 1 then 1 else 0)

section Chain

variable {n a b : ℕ}

lemma chain_apply_chain (i j : Fin n) (hi : i.val + 1 ≠ n) :
    chainMatrix n a b i j = if j.val = i.val + 1 then 1 else 0 := by
  simp [chainMatrix, hi]

lemma chain_apply_last (i : Fin n) (hi : i.val + 1 = n) (j : Fin n) :
    chainMatrix n a b i j = if j.val = 0 then a else if j.val = 1 then b else 0 := by
  simp [chainMatrix, hi]

lemma chain_outDeg_chain (i : Fin n) (hi : i.val + 1 ≠ n) :
    outDeg (chainMatrix n a b) i = 1 := by
  have hlt : i.val + 1 < n := by have := i.isLt; omega
  unfold outDeg
  rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin n)]
  · rw [chain_apply_chain i _ hi]; simp
  · intro j _ hj
    rw [chain_apply_chain i j hi, ite_eq_right (fun h => hj (Fin.ext h))]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma chain_outDeg_last (hn : 2 ≤ n) (i : Fin n) (hi : i.val + 1 = n) :
    outDeg (chainMatrix n a b) i = a + b := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin n)),
      x ∉ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) → chainMatrix n a b i x = 0 := by
    intro x _ hx
    have hx0 : x.val ≠ 0 := fun h => hx (by simp [Fin.ext_iff, h])
    have hx1 : x.val ≠ 1 := fun h => hx (by simp [Fin.ext_iff, h])
    rw [chain_apply_last i hi x, ite_eq_right hx0, ite_eq_right hx1]
  unfold outDeg
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_pair hne,
    chain_apply_last i hi, chain_apply_last i hi]
  simp

/-- The last row of `chainMatrix n a b` applied to a vector. -/
lemma chain_sum_last (hn : 2 ≤ n) (f : Fin n → ℝ) (i : Fin n) (hi : i.val + 1 = n) :
    ∑ j, (chainMatrix n a b i j : ℝ) * f j =
      (a : ℝ) * f ⟨0, by omega⟩ + (b : ℝ) * f ⟨1, by omega⟩ := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin n)),
      x ∉ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) →
        (chainMatrix n a b i x : ℝ) * f x = 0 := by
    intro x _ hx
    have hx0 : x.val ≠ 0 := fun h => hx (by simp [Fin.ext_iff, h])
    have hx1 : x.val ≠ 1 := fun h => hx (by simp [Fin.ext_iff, h])
    rw [chain_apply_last i hi x, ite_eq_right hx0, ite_eq_right hx1]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_pair hne,
    chain_apply_last i hi, chain_apply_last i hi]
  simp

lemma chain_walk (p : Fin n) :
    ∀ (t : ℕ) (q : Fin n), q.val = p.val + t → 0 < (chainMatrix n a b ^ t) p q := by
  intro t
  induction t with
  | zero =>
    intro q hq
    have : q = p := Fin.ext (by omega)
    subst this
    simp
  | succ t ih =>
    intro q hq
    have hlt : p.val + t < n := by have := q.isLt; omega
    have ih' := ih ⟨p.val + t, hlt⟩ rfl
    have hne : (⟨p.val + t, hlt⟩ : Fin n).val + 1 ≠ n := by
      show p.val + t + 1 ≠ n; have := q.isLt; omega
    have hedge : 0 < chainMatrix n a b ⟨p.val + t, hlt⟩ q := by
      rw [chain_apply_chain _ _ hne]
      have : q.val = (⟨p.val + t, hlt⟩ : Fin n).val + 1 := by
        show q.val = p.val + t + 1; omega
      rw [ite_eq_left this]
      exact Nat.one_pos
    exact pos_pow_succ (chainMatrix n a b) ih' hedge

lemma chain_reach (hn : 2 ≤ n) (ha : 0 < a) (i j : Fin n) :
    ∃ k > 0, 0 < (chainMatrix n a b ^ k) i j := by
  have hlast : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by show n - 1 + 1 = n; omega
  have h1 : 0 < (chainMatrix n a b ^ (n - 1 - i.val)) i ⟨n - 1, by omega⟩ :=
    chain_walk i (n - 1 - i.val) ⟨n - 1, by omega⟩
      (by show n - 1 = i.val + (n - 1 - i.val); have := i.isLt; omega)
  have h2 : 0 < (chainMatrix n a b ^ 1) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
    rw [pow_one, chain_apply_last ⟨n - 1, by omega⟩ hlast ⟨0, by omega⟩]
    simpa using ha
  have h3 : 0 < (chainMatrix n a b ^ j.val) ⟨0, by omega⟩ j :=
    chain_walk ⟨0, by omega⟩ j.val j (by show j.val = 0 + j.val; omega)
  exact ⟨(n - 1 - i.val) + 1 + j.val, by omega, pos_pow_add _ (pos_pow_add _ h1 h2) h3⟩

lemma chain_irreducible (hn : 2 ≤ n) (ha : 0 < a) :
    ((chainMatrix n a b).map (Nat.cast : ℕ → ℝ)).IsIrreducible :=
  (isIrreducible_nat_iff _).mpr (chain_reach hn ha)

lemma chain_eigen_step {v : Fin n → ℝ} {r : ℝ}
    (hv : ((chainMatrix n a b).map (Nat.cast : ℕ → ℝ)) *ᵥ v = r • v)
    (m : ℕ) (hm : m + 1 < n) : v ⟨m + 1, hm⟩ = r * v ⟨m, by omega⟩ := by
  have h := congrFun hv ⟨m, by omega⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h
  have hne : (⟨m, by omega⟩ : Fin n).val + 1 ≠ n := by show m + 1 ≠ n; omega
  have hc : (⟨m + 1, hm⟩ : Fin n).val = (⟨m, by omega⟩ : Fin n).val + 1 := rfl
  rw [Finset.sum_eq_single (⟨m + 1, hm⟩ : Fin n)] at h
  · rw [chain_apply_chain _ _ hne, ite_eq_left hc, Nat.cast_one, one_mul] at h
    exact h
  · intro j _ hj
    rw [chain_apply_chain _ j hne, ite_eq_right (fun h => hj (Fin.ext h)), Nat.cast_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma chain_eigen_pow {v : Fin n → ℝ} {r : ℝ}
    (hv : ((chainMatrix n a b).map (Nat.cast : ℕ → ℝ)) *ᵥ v = r • v) (h0 : 0 < n) :
    ∀ (m : ℕ) (hm : m < n), v ⟨m, hm⟩ = r ^ m * v ⟨0, h0⟩ := by
  intro m
  induction m with
  | zero => intro hm; simp
  | succ m ih =>
    intro hm
    rw [chain_eigen_step hv m hm, ih (by omega)]
    ring

/-- Eigenvalue relation: an eigenvector with `v₀ ≠ 0` forces `r^n = a + b r`. -/
lemma chain_eigen_relation (hn : 2 ≤ n) {v : Fin n → ℝ} {r : ℝ}
    (hv : ((chainMatrix n a b).map (Nat.cast : ℕ → ℝ)) *ᵥ v = r • v)
    (hv0 : 0 < v ⟨0, by omega⟩) : r ^ n = a + b * r := by
  have hlast : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by show n - 1 + 1 = n; omega
  have h := congrFun hv ⟨n - 1, by omega⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [chain_sum_last hn v _ hlast, chain_eigen_pow hv (by omega) 1 (by omega),
    chain_eigen_pow hv (by omega) (n - 1) (by omega)] at h
  have hpow : r * r ^ (n - 1) = r ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have h2 : ((a : ℝ) + b * r) * v ⟨0, by omega⟩ = r ^ n * v ⟨0, by omega⟩ := by
    calc ((a : ℝ) + b * r) * v ⟨0, by omega⟩
        = (a : ℝ) * v ⟨0, by omega⟩ + (b : ℝ) * (r ^ 1 * v ⟨0, by omega⟩) := by ring
      _ = r * (r ^ (n - 1) * v ⟨0, by omega⟩) := h
      _ = r ^ n * v ⟨0, by omega⟩ := by rw [← hpow]; ring
  exact (mul_right_cancel₀ hv0.ne' h2).symm

lemma chain_perronRoot_pow [NeZero n] (hn : 2 ≤ n)
    (hirr : ((chainMatrix n a b).map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot (chainMatrix n a b) hirr ^ n = a + b * perronRoot (chainMatrix n a b) hirr := by
  obtain ⟨v, -, -, hvpos, -, hMv, -⟩ := perronRoot_spec _ hirr
  exact chain_eigen_relation hn hMv (hvpos _)

/-- Inverse of `chainMatrix n 1 b` over `ℤ`: `eⱼ ↦ eⱼ₋₁` for `j ≥ 1`, and `e₀ ↦ eₙ₋₁ - b e₀`. -/
def chainInv (n b : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i.val = 0 then ((if j.val + 1 = n then 1 else 0) - (b : ℤ) * (if j.val = 0 then 1 else 0))
  else if j.val + 1 = i.val then 1 else 0

lemma chain_mul_inv (hn : 2 ≤ n) (b : ℕ) :
    (chainMatrix n 1 b).map (Nat.cast : ℕ → ℤ) * chainInv n b = 1 := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  ext i k
  have hk := k.isLt
  have hik := i.isLt
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val + 1 = n
  · have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
    have hzero : ∀ x ∈ (Finset.univ : Finset (Fin n)),
        x ∉ ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) →
          ((chainMatrix n 1 b).map (Nat.cast : ℕ → ℤ)) i x * chainInv n b x k = 0 := by
      intro x _ hx
      have hx0 : x.val ≠ 0 := fun h => hx (by simp [Fin.ext_iff, h])
      have hx1 : x.val ≠ 1 := fun h => hx (by simp [Fin.ext_iff, h])
      rw [Matrix.map_apply, chain_apply_last i hi x, ite_eq_right hx0, ite_eq_right hx1]
      simp
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_pair hne]
    simp only [Matrix.map_apply, chain_apply_last i hi, chainInv, Fin.ext_iff,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    split_ifs <;> norm_num at * <;> omega
  · have hlt : i.val + 1 < n := by omega
    rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin n)]
    · simp only [Matrix.map_apply, chain_apply_chain i _ hi, chainInv, Fin.ext_iff,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      split_ifs <;> norm_num at * <;> omega
    · intro j _ hj
      rw [Matrix.map_apply, chain_apply_chain i j hi, ite_eq_right (fun h => hj (Fin.ext h))]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h

lemma chain_det_isUnit (hn : 2 ≤ n) (b : ℕ) :
    IsUnit ((chainMatrix n 1 b).map (Nat.cast : ℕ → ℤ)).det := by
  have hdet : ((chainMatrix n 1 b).map (Nat.cast : ℕ → ℤ)).det * (chainInv n b).det = 1 := by
    rw [← Matrix.det_mul, chain_mul_inv hn b, Matrix.det_one]
  exact Int.isUnit_iff.mpr (Int.eq_one_or_neg_one_of_mul_eq_one hdet)

end Chain

/-! ## The candidate `e₀ ↦ e₁ ↦ ⋯ ↦ eₙ₋₁ ↦ e₁ ē₀ e₁` -/

/-- The candidate matrix: `eᵢ ↦ eᵢ₊₁` for `i < n - 1`, last row `e₀ + 2 e₁`
(the image `e₁ ē₀ e₁` of `eₙ₋₁` is reduced). -/
def candidateMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := chainMatrix n 1 2

section Candidate

variable {n : ℕ}

lemma candidate_irreducible (hn : 3 ≤ n) :
    ((candidateMatrix n).map (Nat.cast : ℕ → ℝ)).IsIrreducible :=
  chain_irreducible (by omega) Nat.one_pos

lemma candidate_abelianization (hn : 3 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, IsUnit A.det ∧
      ∀ i j, |A i j| ≤ ((candidateMatrix n) i j : ℤ) ∧
        Even (((candidateMatrix n) i j : ℤ) - |A i j|) :=
  ⟨(candidateMatrix n).map (Nat.cast : ℕ → ℤ), chain_det_isUnit (by omega) 2,
    fun i j => by simp⟩

lemma candidate_outDeg (hn : 3 ≤ n) (i : Fin n) :
    outDeg (candidateMatrix n) i = if i.val + 1 = n then 3 else 1 := by
  by_cases hi : i.val + 1 = n
  · rw [ite_eq_left hi]
    exact chain_outDeg_last (by omega) i hi
  · rw [ite_eq_right hi]
    exact chain_outDeg_chain i hi

lemma candidate_odd (hn : 3 ≤ n) (i : Fin n) : Odd (outDeg (candidateMatrix n) i) := by
  rw [candidate_outDeg hn i]
  split_ifs
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

lemma candidate_reduced (hn : 3 ≤ n) (i j : Fin n) :
    2 * candidateMatrix n i j ≤ outDeg (candidateMatrix n) i + 1 := by
  rw [candidate_outDeg hn i]
  by_cases hi : i.val + 1 = n
  · rw [ite_eq_left hi]
    show 2 * chainMatrix n 1 2 i j ≤ 3 + 1
    rw [chain_apply_last i hi]
    split_ifs <;> omega
  · rw [ite_eq_right hi]
    show 2 * chainMatrix n 1 2 i j ≤ 1 + 1
    rw [chain_apply_chain i j hi]
    split_ifs <;> omega

variable [NeZero n]

lemma candidate_perronRoot (hn : 3 ≤ n) :
    perronRoot (candidateMatrix n) (candidate_irreducible hn) = onionPerronRoot n hn := by
  have hpow : perronRoot (candidateMatrix n) (candidate_irreducible hn) ^ n =
      1 + 2 * perronRoot (candidateMatrix n) (candidate_irreducible hn) := by
    have h := chain_perronRoot_pow (n := n) (a := 1) (b := 2) (by omega)
      (candidate_irreducible hn)
    push_cast at h
    exact h
  obtain ⟨_, _, hpos, -⟩ := perronRoot_spec (candidateMatrix n) (candidate_irreducible hn)
  exact onionPerronRoot_unique hn hpos (by linarith)

lemma candidate_valid (hn : 3 ≤ n) : IsValidOnionTransition n (candidateMatrix n) where
  irreducible := candidate_irreducible hn
  expanding := by
    rw [candidate_perronRoot hn]
    exact (onionPerronRoot_spec n hn).1
  abelianization := candidate_abelianization hn
  odd_outDeg := candidate_odd hn
  reduced := candidate_reduced hn

/-- The candidate has the smallest possible entry sum, `n + 2` (`two_add_le_entrySum`). -/
lemma candidate_entrySum (hn : 3 ≤ n) : matrixEntrySum (candidateMatrix n) = n + 2 := by
  have h : ∀ i : Fin n, outDeg (candidateMatrix n) i / 2 =
      if i = ⟨n - 1, by omega⟩ then 1 else 0 := by
    intro i
    rw [candidate_outDeg hn i]
    by_cases hi : i.val + 1 = n
    · rw [ite_eq_left hi, ite_eq_left (Fin.ext (by simp; omega))]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi (by rw [h]; simp; omega))]
  rw [entrySum_eq (candidate_valid hn), Finset.sum_congr rfl fun i _ => h i]
  simp

/-- **The Onion theorem.** For `n ≥ 3` the candidate is valid and attains `μ_n` (the unique
positive root of `x^n - 2x - 1`, see `onionPerronRoot_spec` and `onionPerronRoot_unique`), and no
valid matrix on the `n`-onion does better. -/
theorem onion_theorem (hn : 3 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) ℕ, ∃ hM : IsValidOnionTransition n M,
      perronRoot M hM.irreducible = onionPerronRoot n hn ∧
      ∀ (M' : Matrix (Fin n) (Fin n) ℕ) (hM' : IsValidOnionTransition n M'),
        perronRoot M hM.irreducible ≤ perronRoot M' hM'.irreducible :=
  ⟨candidateMatrix n, candidate_valid hn, candidate_perronRoot hn,
    fun _ hM' => (candidate_perronRoot hn).le.trans (onion_minimal_perron_root hn hM')⟩

end Candidate

end OnionTheorem

/-! # Honest train track maps on the `n`-onion, and the Midas Conjecture

The rest of the file realizes the matrix-level results by actual graph maps, in the framework of
`TrainTrack.lean`:
* `onion_isValid_of_homotopyEquiv`: an irreducible expanding homotopy equivalence of the onion whose
  vertex map does not collapse the two vertices has a valid transition matrix (all five fields of
  `IsValidOnionTransition`, including `reduced`);
* `onion_two_le_perronRoot_of_collapse`: if the vertex map does collapse them, every row sum is
  even and positive, so the stretch factor is at least `2 > μ_n`;
* `onionCandidateMap`: `e₀ ↦ e₁ ↦ ⋯ ↦ eₙ₋₁ ↦ e₁ ē₀ e₁` is an irreducible expanding train track
  homotopy equivalence with transition matrix `candidateMatrix n` (it is not a positive map, so the
  train track property is checked through its turns);
* `onion_min_stretchFactor`: the minimum stretch factor of an irreducible train track map of the
  `n`-onion is `μ_n`;
* `onion_isTrainTrackTransition_min`: equivalently, the minimum Perron root of a train track
  transition matrix on the `n`-onion is `μ_n`, attained by `candidateMatrix n`;
* `midas_onion`, `midasMatrix_onion`: the Midas Conjecture of `MidasConjecture.lean` holds for the
  `n`-onion, for train track maps and for train track transition matrices.
-/

namespace TrainTrack

/-! ## Graph maps and free groups -/

namespace GraphMap

variable {G : Graph}

/-- The endomorphism of the free group on the edges induced by a graph map. -/
def freeHom (f : GraphMap G) : FreeGroup G.E →* FreeGroup G.E :=
  FreeGroup.lift fun e => FreeGroup.mk (f.emap e)

lemma mk_mapPath (f : GraphMap G) (l : List G.Letter) :
    FreeGroup.mk (f.mapPath l) = f.freeHom (FreeGroup.mk l) := by
  induction l with
  | nil => simp [GraphMap.mapPath_nil, ← FreeGroup.one_eq_mk]
  | cons a l ih =>
    rw [GraphMap.mapPath_cons, ← FreeGroup.mul_mk, ih, Graph.mk_cons_eq, map_mul]
    congr 1
    rcases a with ⟨x, b⟩
    cases b
    · simp [GraphMap.letterImage, freeHom, ← FreeGroup.inv_mk, FreeGroup.mk_eq_inv_of]
    · simp [GraphMap.letterImage, freeHom, FreeGroup.mk_eq_of]

/-- A graph map with a homotopy inverse is a homotopy equivalence. -/
theorem isHomotopyEquiv_of_inverse (f g : GraphMap G) (hv : ∀ v, g.vmap (f.vmap v) = v)
    (hgf : ∀ x, g.freeHom (f.freeHom x) = x) (hfg : ∀ x, f.freeHom (g.freeHom x) = x) :
    f.IsHomotopyEquiv := by
  intro u w
  have hred : ∀ {l : List G.Letter}, FreeGroup.IsReduced l → FreeGroup.reduce l = l :=
    fun h => h.reduce_eq
  refine ⟨fun l hl => ⟨Graph.isPath_reduce (f.isPath_mapPath hl.1),
    FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem⟩, ?_, ?_⟩
  · intro l₁ h₁ l₂ h₂ h
    have h0 : FreeGroup.reduce (f.mapPath l₁) = FreeGroup.reduce (f.mapPath l₂) := h
    have h3 := congrArg FreeGroup.mk h0
    rw [FreeGroup.reduce.self, FreeGroup.reduce.self, mk_mapPath, mk_mapPath] at h3
    have h4 := congrArg g.freeHom h3
    rw [hgf, hgf] at h4
    have h5 := congrArg FreeGroup.toWord h4
    rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hred h₁.2, hred h₂.2] at h5
  · intro l' hl'
    refine ⟨FreeGroup.reduce (g.mapPath l'), ⟨?_, ?_⟩, ?_⟩
    · have := Graph.isPath_reduce (g.isPath_mapPath hl'.1)
      rwa [hv, hv] at this
    · exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
    · have h1 : FreeGroup.mk (f.mapPath (FreeGroup.reduce (g.mapPath l'))) = FreeGroup.mk l' := by
        rw [mk_mapPath, FreeGroup.reduce.self, mk_mapPath, hfg]
      show FreeGroup.reduce (f.mapPath (FreeGroup.reduce (g.mapPath l'))) = l'
      calc FreeGroup.reduce (f.mapPath (FreeGroup.reduce (g.mapPath l')))
          = (FreeGroup.mk (f.mapPath (FreeGroup.reduce (g.mapPath l')))).toWord :=
            FreeGroup.toWord_mk.symm
        _ = (FreeGroup.mk l').toWord := by rw [h1]
        _ = l' := by rw [FreeGroup.toWord_mk, hred hl'.2]

/-- Row sums of a transition matrix are the lengths of the edge images. -/
lemma outDeg_transitionMatrix (f : GraphMap G) (e : G.E) :
    outDeg f.transitionMatrix e = (f.emap e).length := by
  show ∑ j, (f.emap e).countP (fun a => a.1 = j) = (f.emap e).length
  induction f.emap e with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih, List.length_cons]
    simp

end GraphMap

/-! ## The `n`-onion -/

/-- The `n`-onion: vertices `false` and `true`, and `n` edges, each from `false` to `true`. -/
abbrev onion (n : ℕ) : Graph where
  V := Bool
  E := Fin n
  src _ := false
  tgt _ := true

section Onion

variable {n : ℕ}

instance [NeZero n] : Nonempty (onion n).E := ⟨(0 : Fin n)⟩

lemma card_onion : Fintype.card (onion n).E = n := Fintype.card_fin n

lemma onion_start (a : (onion n).Letter) : (onion n).start a = !a.2 := by
  rcases a with ⟨x, b⟩; cases b <;> rfl

lemma onion_finish (a : (onion n).Letter) : (onion n).finish a = a.2 := by
  rcases a with ⟨x, b⟩; cases b <;> rfl

/-- A path in the onion has even length iff it is closed. -/
lemma onion_even_length_iff {u w : Bool} {l : List (onion n).Letter}
    (h : (onion n).IsPath u w l) : Even l.length ↔ u = w := by
  induction l generalizing u with
  | nil =>
    simp only [Graph.isPath_nil] at h
    simp [h]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := Graph.isPath_cons.mp h
    rw [onion_start] at h1
    rw [onion_finish] at h2
    rw [List.length_cons, Nat.even_add_one, ih h2, ← h1]
    rcases a with ⟨x, b⟩
    cases b <;> cases w <;> simp

/-- Consecutive letters of a path in the onion cross their edges in opposite directions, so a
reduced path never uses the same edge twice in a row. -/
lemma onion_isChain_ne {u w : Bool} {l : List (onion n).Letter} (hp : (onion n).IsPath u w l)
    (hr : FreeGroup.IsReduced l) : l.IsChain (fun a b => a.1 ≠ b.1) := by
  induction l generalizing u with
  | nil => exact List.IsChain.nil
  | cons a l ih =>
    have hp' := (Graph.isPath_cons.mp hp).2
    cases l with
    | nil => exact List.isChain_singleton a
    | cons b l =>
      rw [FreeGroup.isReduced_cons_cons] at hr
      refine List.isChain_cons_cons.mpr ⟨?_, ih hp' hr.2⟩
      intro h
      have h2 := hr.1 h
      have hb := (Graph.isPath_cons.mp hp').1
      rw [onion_start, onion_finish] at hb
      rcases a with ⟨x, s⟩
      rcases b with ⟨y, t⟩
      simp only at h2 hb
      subst h2
      cases s <;> simp at hb

/-- If consecutive entries have distinct images under `g`, each value is taken at most
`⌈length / 2⌉` times. -/
lemma two_mul_countP_le_of_isChain {α β : Type*} [DecidableEq β] (g : α → β) (j : β) :
    ∀ l : List α, l.IsChain (fun a b => g a ≠ g b) →
      2 * l.countP (fun a => g a = j) ≤ l.length + 1
  | [], _ => by simp
  | [a], _ => by
    simp only [List.countP_cons, List.countP_nil, List.length_singleton]
    split_ifs <;> omega
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := two_mul_countP_le_of_isChain g j l h.2.tail
    have hab := h.1
    simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
    by_cases ha : g a = j <;> by_cases hb : g b = j
    · exact absurd (ha.trans hb.symm) hab
    all_goals simp only [ha, hb, ite_true, ite_false]; omega

lemma onion_reduced_bound (f : GraphMap (onion n)) (e j : (onion n).E) :
    2 * f.transitionMatrix e j ≤ outDeg f.transitionMatrix e + 1 := by
  rw [GraphMap.outDeg_transitionMatrix]
  exact two_mul_countP_le_of_isChain Prod.fst j _ (onion_isChain_ne (f.isPath e) (f.isReduced e))

lemma onion_odd_outDeg (f : GraphMap (onion n)) (hφ : f.vmap false ≠ f.vmap true)
    (e : (onion n).E) : Odd (outDeg f.transitionMatrix e) := by
  rw [GraphMap.outDeg_transitionMatrix, ← Nat.not_even_iff_odd,
    onion_even_length_iff (f.isPath e)]
  exact hφ

lemma onion_two_le_outDeg (f : GraphMap (onion n)) (hφ : f.vmap false = f.vmap true)
    (e : (onion n).E) : 2 ≤ outDeg f.transitionMatrix e := by
  rw [GraphMap.outDeg_transitionMatrix]
  obtain ⟨k, hk⟩ := (onion_even_length_iff (f.isPath e)).mpr hφ
  have hne : (f.emap e).length ≠ 0 := fun h => f.ne_nil e (List.eq_nil_of_length_eq_zero h)
  omega

/-! ### The abelianization has determinant `±1` -/

lemma onion_boundary_apply (c : (onion n).E → ℤ) (v : Bool) :
    (onion n).boundary c v = if v then ∑ e, c e else -∑ e, c e := by
  cases v <;> simp [Graph.boundary, Finset.sum_neg_distrib]

lemma onion_mem_cycles {c : (onion n).E → ℤ} : c ∈ (onion n).cycles ↔ ∑ e, c e = 0 := by
  constructor
  · intro h
    have := congrFun (h : (onion n).boundary c = 0) true
    rwa [onion_boundary_apply, ite_eq_left rfl] at this
  · intro h
    show (onion n).boundary c = 0
    funext v
    rw [onion_boundary_apply]
    cases v <;> simp [h]

/-- `onionSign a b` is the value at the top vertex of `δ_a - δ_b`. A path from `b` to `a`
crosses the edges with total signed count `onionSign a b`. -/
def onionSign (a b : Bool) : ℤ := (Pi.single a 1 - Pi.single b 1 : Bool → ℤ) true

lemma onion_signedMatrix_rowSum (f : GraphMap (onion n)) (e : (onion n).E) :
    ∑ j, f.signedMatrix e j = onionSign (f.vmap true) (f.vmap false) := by
  have h := congrFun ((onion n).boundary_signedVec (f.isPath e)) true
  rw [onion_boundary_apply, ite_eq_left rfl] at h
  exact h

lemma onionSign_mul_self {a b : Bool} (h : b ≠ a) : onionSign a b * onionSign a b = 1 := by
  cases a <;> cases b <;> simp_all [onionSign]

/-- On the onion, the chain map of a homotopy equivalence that does not collapse the two vertices
is invertible over `ℤ`: it is onto the cycle space `{c | ∑ c = 0}`, and every row sums to the
same `ε = ±1`. -/
lemma onion_isUnit_det [NeZero n] (f : GraphMap (onion n)) (hf : f.IsHomotopyEquiv)
    (hφ : f.vmap false ≠ f.vmap true) : IsUnit f.signedMatrix.det := by
  have hrow := onion_signedMatrix_rowSum f
  have hεε := onionSign_mul_self hφ
  have hsingle : ∀ (i : (onion n).E) (x : ℤ),
      Pi.single i x ᵥ* f.signedMatrix = x • f.signedMatrix i := by
    intro i x
    funext j
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_surjective_iff_isUnit]
  intro d
  let ε : ℤ := onionSign (f.vmap true) (f.vmap false)
  let e₀ : (onion n).E := (0 : Fin n)
  have hmem : d - ((∑ j, d j) * ε) • f.signedMatrix e₀ ∈ (onion n).cycles := by
    rw [onion_mem_cycles]
    have h : ∑ j, (d - ((∑ j, d j) * ε) • f.signedMatrix e₀) j =
        (∑ j, d j) - (∑ j, d j) * (ε * ε) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hrow]
      ring
    rw [h, hεε, mul_one, sub_self]
  obtain ⟨z, -, hz⟩ := f.cycles_surjOn hf hmem
  have hz' : z ᵥ* f.signedMatrix = d - ((∑ j, d j) * ε) • f.signedMatrix e₀ := hz
  refine ⟨z + Pi.single e₀ ((∑ j, d j) * ε), ?_⟩
  show (z + Pi.single e₀ ((∑ j, d j) * ε)) ᵥ* f.signedMatrix = d
  rw [Matrix.add_vecMul, hz', hsingle, sub_add_cancel]

/-! ### Honest maps give valid matrices -/

/-- **Onion bridge.** An irreducible expanding homotopy equivalence of the onion that does not
collapse the two vertices has a valid transition matrix. -/
theorem onion_isValid_of_homotopyEquiv [NeZero n] (f : GraphMap (onion n))
    (hf : f.IsHomotopyEquiv)
    (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (hexp : 1 < perronRoot f.transitionMatrix hirr) (hφ : f.vmap false ≠ f.vmap true) :
    OnionTheorem.IsValidOnionTransition n f.transitionMatrix where
  irreducible := hirr
  expanding := hexp
  abelianization := ⟨f.signedMatrix, onion_isUnit_det f hf hφ,
    fun e e' => (onion n).signedVec_bound (f.emap e) e'⟩
  odd_outDeg := onion_odd_outDeg f hφ
  reduced := onion_reduced_bound f

/-- If the vertex map collapses the onion's two vertices, every edge goes to a nontrivial closed
path, every row sum is even and positive, and the Perron root is at least `2`. -/
theorem onion_two_le_perronRoot_of_collapse [NeZero n] (f : GraphMap (onion n))
    (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (hφ : f.vmap false = f.vmap true) : 2 ≤ perronRoot f.transitionMatrix hirr := by
  have := OnionTheorem.le_perronRoot_of_le_outDeg f.transitionMatrix hirr 2
    (onion_two_le_outDeg f hφ)
  exact_mod_cast this

/-- Every irreducible expanding train track map on the onion stretches by at least `μ_n`. -/
theorem onion_le_stretchFactor [NeZero n] (hn : 3 ≤ n) (g : GraphMap (onion n))
    (hg : g.IsIrreducibleTrainTrack) : OnionTheorem.onionPerronRoot n hn ≤ g.stretchFactor hg := by
  by_cases hφ : g.vmap false = g.vmap true
  · exact (OnionTheorem.onion_lt_two hn).le.trans
      (onion_two_le_perronRoot_of_collapse g hg.irreducible hφ)
  · exact OnionTheorem.onion_minimal_perron_root hn
      (onion_isValid_of_homotopyEquiv g hg.homotopyEquiv hg.irreducible hg.expanding hφ)

/-- Every irreducible expanding train track map on the onion has entry sum at least `n + 2`. -/
theorem onion_two_add_le_entrySum [NeZero n] (hn : 3 ≤ n) (g : GraphMap (onion n))
    (hg : g.IsIrreducibleTrainTrack) : n + 2 ≤ matrixEntrySum g.transitionMatrix := by
  by_cases hφ : g.vmap false = g.vmap true
  · have h : ∑ _e : (onion n).E, 2 ≤ ∑ e, outDeg g.transitionMatrix e :=
      Finset.sum_le_sum fun e _ => onion_two_le_outDeg g hφ e
    rw [Finset.sum_const, Finset.card_univ, card_onion, smul_eq_mul] at h
    have hdef : matrixEntrySum g.transitionMatrix = ∑ e, outDeg g.transitionMatrix e := rfl
    omega
  · exact OnionTheorem.two_add_le_entrySum
      (onion_isValid_of_homotopyEquiv g hg.homotopyEquiv hg.irreducible hg.expanding hφ)

end Onion

/-! ## The minimizer `e₀ ↦ e₁ ↦ ⋯ ↦ eₙ₋₁ ↦ e₁ ē₀ e₁` as a graph map -/

section OnionCandidate

variable {n : ℕ}

/-- The candidate map: `eᵢ ↦ eᵢ₊₁` for `i < n - 1`, and `eₙ₋₁ ↦ e₁ ē₀ e₁`. -/
def onionCandidateMap (n : ℕ) (hn : 3 ≤ n) : GraphMap (onion n) where
  vmap := id
  emap i :=
    if h : i.val + 1 = n then
      [(⟨1, by omega⟩, true), (⟨0, by omega⟩, false), (⟨1, by omega⟩, true)]
    else [(⟨i.val + 1, by have := i.isLt; omega⟩, true)]
  isPath i := by split_ifs <;> simp [Graph.start, Graph.finish]
  ne_nil i := by split_ifs <;> simp
  isReduced i := by
    split_ifs
    · simp [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton]
    · exact FreeGroup.IsReduced.singleton

/-- Its homotopy inverse: `e₀ ↦ e₀ ēₙ₋₁ e₀`, and `eⱼ ↦ eⱼ₋₁` for `j ≥ 1`. -/
def onionCandidateInvMap (n : ℕ) (hn : 3 ≤ n) : GraphMap (onion n) where
  vmap := id
  emap j :=
    if h : j.val = 0 then
      [(⟨0, by omega⟩, true), (⟨n - 1, by omega⟩, false), (⟨0, by omega⟩, true)]
    else [(⟨j.val - 1, by have := j.isLt; omega⟩, true)]
  isPath j := by split_ifs <;> simp [Graph.start, Graph.finish]
  ne_nil j := by split_ifs <;> simp
  isReduced j := by
    split_ifs
    · simp [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton, Fin.ext_iff]
      omega
    · exact FreeGroup.IsReduced.singleton

lemma mk_triple {α : Type*} (a b c : α) :
    FreeGroup.mk [(a, true), (b, false), (c, true)] =
      FreeGroup.of a * (FreeGroup.of b)⁻¹ * FreeGroup.of c := rfl

variable (hn : 3 ≤ n)
include hn

lemma onionCandidateHom_last (i : (onion n).E) (h : i.val + 1 = n) :
    (onionCandidateMap n hn).freeHom (FreeGroup.of i) =
      FreeGroup.of (⟨1, by omega⟩ : (onion n).E) *
        (FreeGroup.of (⟨0, by omega⟩ : (onion n).E))⁻¹ *
          FreeGroup.of (⟨1, by omega⟩ : (onion n).E) := by
  simp only [GraphMap.freeHom, FreeGroup.lift_apply_of, onionCandidateMap]
  rw [dite_eq_left h]
  exact mk_triple _ _ _

lemma onionCandidateHom_lt (i : (onion n).E) (h : i.val + 1 ≠ n) :
    (onionCandidateMap n hn).freeHom (FreeGroup.of i) =
      FreeGroup.of (⟨i.val + 1, by have := i.isLt; omega⟩ : (onion n).E) := by
  simp only [GraphMap.freeHom, FreeGroup.lift_apply_of, onionCandidateMap]
  rw [dite_eq_right h]
  rfl

lemma onionCandidateHom_zero :
    (onionCandidateMap n hn).freeHom (FreeGroup.of (⟨0, by omega⟩ : (onion n).E)) =
      FreeGroup.of (⟨1, by omega⟩ : (onion n).E) :=
  onionCandidateHom_lt hn _ (by show 0 + 1 ≠ n; omega)

lemma onionCandidateInvHom_zero (j : (onion n).E) (h : j.val = 0) :
    (onionCandidateInvMap n hn).freeHom (FreeGroup.of j) =
      FreeGroup.of (⟨0, by omega⟩ : (onion n).E) *
        (FreeGroup.of (⟨n - 1, by omega⟩ : (onion n).E))⁻¹ *
          FreeGroup.of (⟨0, by omega⟩ : (onion n).E) := by
  simp only [GraphMap.freeHom, FreeGroup.lift_apply_of, onionCandidateInvMap]
  rw [dite_eq_left h]
  exact mk_triple _ _ _

lemma onionCandidateInvHom_pos (j : (onion n).E) (h : j.val ≠ 0) :
    (onionCandidateInvMap n hn).freeHom (FreeGroup.of j) =
      FreeGroup.of (⟨j.val - 1, by have := j.isLt; omega⟩ : (onion n).E) := by
  simp only [GraphMap.freeHom, FreeGroup.lift_apply_of, onionCandidateInvMap]
  rw [dite_eq_right h]
  rfl

lemma onionCandidateInvHom_one :
    (onionCandidateInvMap n hn).freeHom (FreeGroup.of (⟨1, by omega⟩ : (onion n).E)) =
      FreeGroup.of (⟨0, by omega⟩ : (onion n).E) := by
  rw [onionCandidateInvHom_pos hn _ (by show 1 ≠ 0; omega)]
  rfl

lemma onionCandidate_left_inv (x : FreeGroup (onion n).E) :
    (onionCandidateInvMap n hn).freeHom ((onionCandidateMap n hn).freeHom x) = x := by
  have hof : ∀ {a b : (onion n).E}, a.val = b.val → FreeGroup.of a = FreeGroup.of b :=
    fun h => congrArg _ (Fin.ext h)
  have hcomp : (onionCandidateInvMap n hn).freeHom.comp (onionCandidateMap n hn).freeHom =
      MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    have hi := i.isLt
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    by_cases h : i.val + 1 = n
    · rw [onionCandidateHom_last hn i h, map_mul, map_mul, map_inv, onionCandidateInvHom_one hn,
        onionCandidateInvHom_zero hn ⟨0, by omega⟩ rfl]
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
        inv_mul_cancel, mul_one]
      exact hof (show n - 1 = i.val by omega)
    · rw [onionCandidateHom_lt hn i h,
        onionCandidateInvHom_pos hn ⟨i.val + 1, by omega⟩ (by show i.val + 1 ≠ 0; omega)]
      exact hof (show i.val + 1 - 1 = i.val by omega)
  have := DFunLike.congr_fun hcomp x
  simpa using this

lemma onionCandidate_right_inv (x : FreeGroup (onion n).E) :
    (onionCandidateMap n hn).freeHom ((onionCandidateInvMap n hn).freeHom x) = x := by
  have hof : ∀ {a b : (onion n).E}, a.val = b.val → FreeGroup.of a = FreeGroup.of b :=
    fun h => congrArg _ (Fin.ext h)
  have hcomp : (onionCandidateMap n hn).freeHom.comp (onionCandidateInvMap n hn).freeHom =
      MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    have hj := j.isLt
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    by_cases h : j.val = 0
    · rw [onionCandidateInvHom_zero hn j h, map_mul, map_mul, map_inv, onionCandidateHom_zero hn,
        onionCandidateHom_last hn ⟨n - 1, by omega⟩ (by show n - 1 + 1 = n; omega)]
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
        inv_mul_cancel, mul_one]
      exact hof (show 0 = j.val by omega)
    · rw [onionCandidateInvHom_pos hn j h,
        onionCandidateHom_lt hn ⟨j.val - 1, by omega⟩ (by show j.val - 1 + 1 ≠ n; omega)]
      exact hof (show j.val - 1 + 1 = j.val by omega)
  have := DFunLike.congr_fun hcomp x
  simpa using this

omit hn in
/-- The turns taken by iterates of the candidate: `{i, i + 1}` and `{1, n - 1}` (never the
illegal turn `{0, n - 1}`, whose two directions the candidate identifies). -/
def onionGoodTurn (n x y : ℕ) : Prop :=
  x + 1 = y ∨ y + 1 = x ∨ (x = 1 ∧ y + 1 = n) ∨ (y = 1 ∧ x + 1 = n)

omit hn in
/-- The index of the edge crossed first (and last) by the image of edge `x`. -/
def onionDir (n x : ℕ) : ℕ := if x + 1 = n then 1 else x + 1

lemma onionGoodTurn_dir {x y : ℕ} (hx : x < n) (hy : y < n) (h : onionGoodTurn n x y) :
    onionGoodTurn n (onionDir n x) (onionDir n y) := by
  unfold onionGoodTurn onionDir at *
  split_ifs <;> omega

lemma onionGoodTurn_ne {x y : ℕ} (h : onionGoodTurn n x y) : x ≠ y := by
  unfold onionGoodTurn at h
  omega

lemma onionCandidate_letterImage (a : (onion n).Letter) :
    ((onionCandidateMap n hn).letterImage a).IsChain
        (fun x y => onionGoodTurn n x.1.val y.1.val) ∧
      (∀ y ∈ ((onionCandidateMap n hn).letterImage a).head?, y.1.val = onionDir n a.1.val) ∧
      (∀ y ∈ ((onionCandidateMap n hn).letterImage a).getLast?, y.1.val = onionDir n a.1.val) ∧
      (onionCandidateMap n hn).letterImage a ≠ [] := by
  rcases a with ⟨x, b⟩
  by_cases h : x.val + 1 = n
  · cases b <;> simp [GraphMap.letterImage, onionCandidateMap, h, onionDir, onionGoodTurn,
      FreeGroup.invRev]
  · cases b <;> simp [GraphMap.letterImage, onionCandidateMap, h, onionDir, FreeGroup.invRev]

lemma onionCandidate_mapPath_isChain :
    ∀ l : List (onion n).Letter, l.IsChain (fun x y => onionGoodTurn n x.1.val y.1.val) →
      ((onionCandidateMap n hn).mapPath l).IsChain (fun x y => onionGoodTurn n x.1.val y.1.val)
  | [], _ => by simp [GraphMap.mapPath_nil]
  | [a], _ => by
    rw [GraphMap.mapPath_cons, GraphMap.mapPath_nil, List.append_nil]
    exact (onionCandidate_letterImage hn a).1
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := onionCandidate_mapPath_isChain (b :: l) h.2
    rw [GraphMap.mapPath_cons]
    refine List.isChain_append.mpr ⟨(onionCandidate_letterImage hn a).1, ih, ?_⟩
    intro x hx y hy
    rw [GraphMap.mapPath_cons,
      List.head?_append_of_ne_nil _ (onionCandidate_letterImage hn b).2.2.2] at hy
    rw [(onionCandidate_letterImage hn a).2.2.1 x hx, (onionCandidate_letterImage hn b).2.1 y hy]
    exact onionGoodTurn_dir hn a.1.isLt b.1.isLt h.1

/-- The candidate is a train track map: every iterate only takes the turns `onionGoodTurn`. -/
lemma onionCandidateMap_isTrainTrack : (onionCandidateMap n hn).IsTrainTrack := by
  have hchain : ∀ k e, ((onionCandidateMap n hn).iterate k e).IsChain
      (fun x y => onionGoodTurn n x.1.val y.1.val) := by
    intro k e
    induction k with
    | zero => exact List.isChain_singleton _
    | succ k ih =>
      rw [GraphMap.iterate_succ]
      exact onionCandidate_mapPath_isChain hn _ ih
  intro k e
  exact (hchain k e).imp fun a b h hab => absurd (congrArg Fin.val hab) (onionGoodTurn_ne hn h)

lemma onionCandidateMap_transitionMatrix :
    (onionCandidateMap n hn).transitionMatrix = OnionTheorem.candidateMatrix n := by
  ext i j
  simp only [GraphMap.transitionMatrix, onionCandidateMap, OnionTheorem.candidateMatrix,
    OnionTheorem.chainMatrix]
  by_cases h : i.val + 1 = n
  · rw [dite_eq_left h, ite_eq_left h]
    simp [List.countP_cons, Fin.ext_iff]
    split_ifs <;> omega
  · rw [dite_eq_right h, ite_eq_right h]
    simp [List.countP_cons, Fin.ext_iff]
    split_ifs <;> omega

lemma onionCandidateMap_irreducible :
    ((onionCandidateMap n hn).transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [onionCandidateMap_transitionMatrix hn]
  exact OnionTheorem.candidate_irreducible hn

lemma onionCandidateMap_stretch [NeZero n] :
    perronRoot (onionCandidateMap n hn).transitionMatrix (onionCandidateMap_irreducible hn) =
      OnionTheorem.onionPerronRoot n hn := by
  rw [perronRoot_congr (onionCandidateMap_transitionMatrix hn)]
  exact OnionTheorem.candidate_perronRoot hn

/-- The candidate is an honest irreducible expanding train track map of the onion. -/
theorem onionCandidateMap_irreducibleTrainTrack [NeZero n] :
    (onionCandidateMap n hn).IsIrreducibleTrainTrack where
  homotopyEquiv := GraphMap.isHomotopyEquiv_of_inverse _ (onionCandidateInvMap n hn)
    (fun _ => rfl) (onionCandidate_left_inv hn) (onionCandidate_right_inv hn)
  trainTrack := onionCandidateMap_isTrainTrack hn
  irreducible := onionCandidateMap_irreducible hn
  expanding := by
    rw [onionCandidateMap_stretch hn]
    exact (OnionTheorem.onionPerronRoot_spec n hn).1

/-- **The Onion theorem for train track maps.** The candidate stretches by `μ_n`, and every
irreducible expanding train track map of the `n`-onion stretches by at least `μ_n`. -/
theorem onion_min_stretchFactor [NeZero n] :
    (onionCandidateMap n hn).stretchFactor (onionCandidateMap_irreducibleTrainTrack hn) =
        OnionTheorem.onionPerronRoot n hn ∧
      ∀ (g : GraphMap (onion n)) (hg : g.IsIrreducibleTrainTrack),
        OnionTheorem.onionPerronRoot n hn ≤ g.stretchFactor hg :=
  ⟨onionCandidateMap_stretch hn, onion_le_stretchFactor hn⟩

/-- **The Midas Conjecture holds for the `n`-onion, `n ≥ 3`.** -/
theorem midas_onion [NeZero n] : MidasConjecture (onion n) := by
  intro _
  refine ⟨onionCandidateMap n hn, onionCandidateMap_irreducibleTrainTrack hn, ?_, ?_⟩
  · intro g hg
    rw [onionCandidateMap_transitionMatrix hn, OnionTheorem.candidate_entrySum hn]
    exact onion_two_add_le_entrySum hn g hg
  · intro g hg
    calc (onionCandidateMap n hn).stretchFactor _ = OnionTheorem.onionPerronRoot n hn :=
          onionCandidateMap_stretch hn
      _ ≤ g.stretchFactor hg := onion_le_stretchFactor hn g hg

/-- The candidate matrix is a train track transition matrix. -/
lemma onionCandidate_isTrainTrackTransition [NeZero n] :
    IsTrainTrackTransition (onion n) (OnionTheorem.candidateMatrix n) :=
  ⟨onionCandidateMap n hn, onionCandidateMap_irreducibleTrainTrack hn,
    onionCandidateMap_transitionMatrix hn⟩

/-- **The Onion theorem for train track transition matrices.** The minimum Perron root of a train
track transition matrix on the `n`-onion is `μ_n`, attained by the candidate matrix. -/
theorem onion_isTrainTrackTransition_min [NeZero n] :
    perronRoot (OnionTheorem.candidateMatrix n)
        (onionCandidate_isTrainTrackTransition hn).irreducible = OnionTheorem.onionPerronRoot n hn ∧
      ∀ (M : Matrix (onion n).E (onion n).E ℕ) (hM : IsTrainTrackTransition (onion n) M),
        OnionTheorem.onionPerronRoot n hn ≤ perronRoot M hM.irreducible := by
  refine ⟨OnionTheorem.candidate_perronRoot hn, ?_⟩
  rintro M ⟨g, hg, rfl⟩
  exact onion_le_stretchFactor hn g hg

/-- **The matrix-level Midas Conjecture holds for the `n`-onion, `n ≥ 3`**, over train track
transition matrices. -/
theorem midasMatrix_onion [NeZero n] : MidasConjectureMatrix (onion n) :=
  midasConjectureMatrix_of_midasConjecture (midas_onion hn)

end OnionCandidate

end TrainTrack
