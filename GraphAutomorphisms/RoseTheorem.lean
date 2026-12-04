import PerronFrobenius
import HamSongLemma
import Irreducible
import TrainTrack
import MidasConjecture
import RootsAndPolynomials

open Matrix TrainTrack

/-!
# Rose Theorem (Lean 4)

For `n ≥ 3`, the minimum Perron root of a valid expanding transition matrix on the
`n`-rose is `λ_n`, the real root `> 1` of `x^n - x - 1`.

Conventions
* `M i j` = number of times the image of `e_i` crosses `e_j` (row convention, matching
  `HamSongLemma`). A column convention gives the transpose, which has the same Perron root.
* Entries are `ℕ`.

Imported results
* `Irreducible`  : `perronRoot`, `perronRoot_spec`, `perronRoot_unique`, `perronRoot_congr`,
                   `isIrreducible_nat_iff`, `pos_pow_add`
* `HamSongLemma` : `Ham_Song`, `matrixEntrySum`, `outDeg`, `one_le_outDeg`,
                   `exists_first_edge`, `pos_pow_succ`
* `TrainTrack`   : `card_succ_le_entrySum` (gives `entrySum_lower`),
                   `GraphMap.isValidTransition_of_homotopyEquiv` (gives
                   `rose_isValid_of_homotopyEquiv`), and the graph-map framework

Dependency graph of the main proof (ρ := Perron root of `M`):
* `entrySum_lower`               : n + 1 ≤ entrySum M                 (`card_succ_le_entrySum`)
* `rose_large_entry_bound`       : n + 2 ≤ entrySum M → λ_n ≤ ρ      (Ham_Song + λ_n^n = λ_n + 1 < 3)
* `entrySum_succ_classification` : entrySum M = n + 1 → ∃ k, 1 ≤ k < n ∧ ρ^n = ρ^k + 1
* `RoseRoots.rose_root_minimal`  : finishes the n + 1 case
* `candidate_*`                  : the candidate matrix is valid and attains λ_n

The last part of the file realizes this by honest train track maps in the framework of
`TrainTrack.lean`, and proves the Midas Conjecture of `MidasConjecture.lean` for the `n`-rose:
`TrainTrack.midas_rose` (train track maps) and `TrainTrack.midasMatrix_rose` (train track
transition matrices).
-/

namespace RoseTheorem

/-- Transition matrices of irreducible, expanding train track maps on the `n`-rose.

The train track property itself is not used in the minimality argument, so it is omitted.
What the argument uses is:
* irreducibility of `M`;
* expansion, `ρ(M) > 1`;
* the map is a homotopy equivalence, hence induces an automorphism of `F_n`, hence its
  abelianization `A` lies in `GL_n(ℤ)`. Here `A i j` is the exponent sum of `e_j` in the
  image of `e_i`, so `|A i j| ≤ M i j` and `M i j ≡ A i j (mod 2)`.

(Note the determinant condition is on `A`, not on `M`: `M` itself need not be unimodular.)
This is `TrainTrack.IsValidTransition` specialized to the rose (`TrainTrack.isValidTransition_rose_iff`);
the bridge from honest maps is `TrainTrack.rose_isValid_of_homotopyEquiv` at the end of this file. -/
structure IsValidRoseTransition (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℕ) : Prop where
  irreducible : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible
  expanding : 1 < perronRoot M irreducible
  abelianization :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, IsUnit A.det ∧
      ∀ i j, |A i j| ≤ (M i j : ℤ) ∧ Even ((M i j : ℤ) - |A i j|)

section Lower

variable {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℕ}

lemma isValid_pos_pow (hM : IsValidRoseTransition n M) :
    ∀ i j, ∃ k > 0, 0 < (M ^ k) i j :=
  (isIrreducible_nat_iff M).mp hM.irreducible

/-- A valid matrix has entry sum at least `n + 1` (the rose case of
`TrainTrack.card_succ_le_entrySum`). -/
lemma entrySum_lower (hM : IsValidRoseTransition n M) : n + 1 ≤ matrixEntrySum M := by
  simpa using card_succ_le_entrySum M hM.irreducible hM.expanding

/-- Large entry sum case. -/
lemma rose_large_entry_bound (hn : 3 ≤ n) (hM : IsValidRoseTransition n M)
    (hsum : n + 2 ≤ matrixEntrySum M) :
    RoseRoots.rosePerronRoot n hn ≤ perronRoot M hM.irreducible := by
  obtain ⟨hgt, heq⟩ := RoseRoots.rose_matrix_perron_root n hn
  have hlt2 := RoseRoots.rose_lt_two hn
  have hHS : (matrixEntrySum M : ℝ) - ((n : ℝ) - 1) ≤
      (perronRoot M hM.irreducible) ^ n := by
    have h := Ham_Song M hM.irreducible
    rw [Fintype.card_fin] at h
    exact h
  have hsum' : (n : ℝ) + 2 ≤ (matrixEntrySum M : ℝ) := by exact_mod_cast hsum
  have h3 : (3 : ℝ) ≤ (perronRoot M hM.irreducible) ^ n := by linarith
  have hρnn : 0 ≤ perronRoot M hM.irreducible := by linarith [hM.expanding]
  by_contra hlt
  have hlt' := not_le.mp hlt
  have hpow : (perronRoot M hM.irreducible) ^ n ≤
      (RoseRoots.rosePerronRoot n hn) ^ n :=
    pow_le_pow_left₀ hρnn hlt'.le n
  linarith

lemma rose_sum_two_le
    {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (a b : α) (hab : a ≠ b) :
    f a + f b ≤ ∑ x, f x := by
  classical
  calc
    f a + f b = ∑ x ∈ ({a, b} : Finset α), f x := by
      rw [Finset.sum_pair hab]
    _ ≤ ∑ x : α, f x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro x hx hnot
      exact Nat.zero_le _

lemma rose_exists_one_of_sum_one
    {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (hsum : ∑ a, f a = 1) :
    ∃ c, f c = 1 ∧ ∀ j, j ≠ c → f j = 0 := by
  classical
  have hex : ∃ c, 0 < f c := by
    by_contra h
    push Not at h
    have hz : ∀ c, f c = 0 := by
      intro c
      have := h c
      omega
    have hzero : ∑ c, f c = 0 := Finset.sum_eq_zero fun c _ => hz c
    omega
  obtain ⟨c, hcpos⟩ := hex
  have hle : f c ≤ ∑ a, f a :=
    Finset.single_le_sum (f := f) (fun a _ => Nat.zero_le _) (Finset.mem_univ c)
  have hc : f c = 1 := by omega
  have hzero : ∀ j, j ≠ c → f j = 0 := by
    intro j hj
    by_contra hne
    have hjpos : 0 < f j := by omega
    have hpair := rose_sum_two_le f c j (Ne.symm hj)
    omega
  exact ⟨c, hc, hzero⟩

lemma entrySum_succ_classification (hn : 3 ≤ n) (hM : IsValidRoseTransition n M)
    (hsum : matrixEntrySum M = n + 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
      perronRoot M hM.irreducible ^ n =
        perronRoot M hM.irreducible ^ k + 1 := by
  classical

  let ρ : ℝ := perronRoot M hM.irreducible

  obtain ⟨v, w, hρpos, hvpos, hwpos, hMv0, hwM, hnorm, honly, hgeo, halg⟩ :=
    perronRoot_spec M hM.irreducible

  have hMv :
      (M.map (Nat.cast : ℕ → ℝ)) *ᵥ v = ρ • v := hMv0

  have hrowvec (i : Fin n) :
      (∑ j : Fin n, (M i j : ℝ) * v j) = ρ * v i := by
    have hi := congrFun hMv i
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] using hi

  have hdeg : ∀ i : Fin n, 1 ≤ outDeg M i :=
    fun i => one_le_outDeg M (isValid_pos_pow hM) i

  have hdegsum : (∑ i : Fin n, outDeg M i) = n + 1 := by
    simpa [matrixEntrySum, outDeg] using hsum

  have hdelta : (∑ i : Fin n, (outDeg M i - 1)) = 1 := by
    have haux :
        (∑ i : Fin n, (outDeg M i - 1)) + n = n + 1 := by
      calc
        (∑ i : Fin n, (outDeg M i - 1)) + n =
            ∑ i : Fin n, ((outDeg M i - 1) + 1) := by
          rw [Finset.sum_add_distrib]; simp
        _ = ∑ i : Fin n, outDeg M i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Nat.sub_add_cancel (hdeg i)
        _ = n + 1 := hdegsum
    omega

  let δ : Fin n → ℕ := fun i => outDeg M i - 1
  have hδsum : (∑ i : Fin n, δ i) = 1 := by
    simpa [δ] using hdelta

  obtain ⟨b, hbδ, hδzero⟩ := rose_exists_one_of_sum_one δ hδsum

  have hbdeg : outDeg M b = 2 := by
    dsimp [δ] at hbδ
    omega

  have hrowdeg : ∀ i : Fin n, i ≠ b → outDeg M i = 1 := by
    intro i hi
    have hz := hδzero i hi
    have hi1 := hdeg i
    dsimp [δ] at hz
    omega

  obtain ⟨A, hAunit, hAentry⟩ := hM.abelianization

  have hdetFormula :
      A.det =
        ∑ π : Equiv.Perm (Fin n),
          (↑↑(Equiv.Perm.sign π) : ℤ) *
            ∏ i : Fin n, A i (π i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp [Matrix.transpose_apply]

  have hdetNZ : A.det ≠ 0 := by
    rcases Int.isUnit_iff.mp hAunit with h | h <;> simp [h]

  have hsumNZ :
      (∑ π : Equiv.Perm (Fin n),
        (↑↑(Equiv.Perm.sign π) : ℤ) *
          ∏ i : Fin n, A i (π i)) ≠ 0 := by
    rw [← hdetFormula]
    exact hdetNZ

  have hexterm :
      ∃ σ : Equiv.Perm (Fin n),
        (↑↑(Equiv.Perm.sign σ) : ℤ) *
          ∏ i : Fin n, A i (σ i) ≠ 0 := by
    by_contra h
    have hz :
        ∀ π : Equiv.Perm (Fin n),
          (↑↑(Equiv.Perm.sign π) : ℤ) *
            ∏ i : Fin n, A i (π i) = 0 := by
      intro π
      by_contra hne
      exact h ⟨π, hne⟩
    exact hsumNZ (Finset.sum_eq_zero fun π hπ => hz π)

  obtain ⟨σ, hterm⟩ := hexterm

  have hprodNZ : (∏ i : Fin n, A i (σ i)) ≠ 0 := by
    intro hz
    apply hterm
    simp [hz]

  have hfactorNZ : ∀ i : Fin n, A i (σ i) ≠ 0 := by
    intro i hi
    exact hprodNZ (Finset.prod_eq_zero (Finset.mem_univ i) hi)

  have hMsel : ∀ i : Fin n, i ≠ b → M i (σ i) = 1 := by
    intro i hi
    have hposAbs : (0 : ℤ) < |A i (σ i)| :=
      abs_pos.mpr (hfactorNZ i)
    have hposCast : (0 : ℤ) < (M i (σ i) : ℤ) :=
      lt_of_lt_of_le hposAbs (hAentry i (σ i)).1
    have hpos : 0 < M i (σ i) := by
      exact_mod_cast hposCast
    have hle : M i (σ i) ≤ outDeg M i := by
      unfold outDeg
      exact Finset.single_le_sum (f := fun j => M i j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ (σ i))
    rw [hrowdeg i hi] at hle
    omega

  have hMzero :
      ∀ i : Fin n, i ≠ b → ∀ j : Fin n, j ≠ σ i → M i j = 0 := by
    intro i hi j hj
    have hpair :
        M i (σ i) + M i j ≤ outDeg M i := by
      unfold outDeg
      exact rose_sum_two_le (fun x => M i x) (σ i) j (Ne.symm hj)
    rw [hMsel i hi, hrowdeg i hi] at hpair
    omega

  have hAzero :
      ∀ i : Fin n, i ≠ b → ∀ j : Fin n, j ≠ σ i → A i j = 0 := by
    intro i hi j hj
    have hle : |A i j| ≤ 0 := by
      have h1 := (hAentry i j).1
      rw [hMzero i hi j hj, Nat.cast_zero] at h1
      exact h1
    have hz : |A i j| = 0 := le_antisymm hle (abs_nonneg _)
    exact abs_eq_zero.mp hz

  have hother :
      ∀ π : Equiv.Perm (Fin n), π ≠ σ →
        ∏ i : Fin n, A i (π i) = 0 := by
    intro π hπ
    by_contra hπprod
    have hπfactor : ∀ i : Fin n, A i (π i) ≠ 0 := by
      intro i hi
      exact hπprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hagree : ∀ i : Fin n, i ≠ b → π i = σ i := by
      intro i hi
      by_contra hne
      exact hπfactor i (hAzero i hi (π i) hne)
    have heq : π = σ := by
      refine Equiv.ext fun i => ?_
      by_cases hi : i = b
      · subst i
        obtain ⟨j, hj⟩ := σ.surjective (π b)
        have hjb : j = b := by
          by_contra hjb
          have hπj : π j = σ j := hagree j hjb
          exact hjb (π.injective (hπj.trans hj))
        have hσb_eq : σ b = π b := by
          rw [hjb] at hj
          exact hj
        exact hσb_eq.symm
      · exact hagree i hi
    exact hπ heq

  let ε : ℤ := ↑↑(Equiv.Perm.sign σ)

  have hdetEq :
      A.det = ε * ∏ i : Fin n, A i (σ i) := by
    rw [hdetFormula]
    exact Finset.sum_eq_single_of_mem σ (Finset.mem_univ σ) (by
      intro π hπ hne
      simp [hother π hne])

  have hεunit : IsUnit ε := by
    exact ⟨Equiv.Perm.sign σ, rfl⟩

  have hεabs : |ε| = 1 := by
    rcases Int.isUnit_iff.mp hεunit with h | h <;> simp [h]

  have hdetAbs : |A.det| = 1 := by
    rcases Int.isUnit_iff.mp hAunit with h | h <;> simp [h]

  have hAabs : ∀ i : Fin n, i ≠ b → |A i (σ i)| = 1 := by
    intro i hi
    have hle : |A i (σ i)| ≤ 1 := by
      have h1 := (hAentry i (σ i)).1
      rw [hMsel i hi, Nat.cast_one] at h1
      exact h1
    have hpos : 0 < |A i (σ i)| := abs_pos.mpr (hfactorNZ i)
    have hge : 1 ≤ |A i (σ i)| := hpos
    exact le_antisymm hle hge

  have hprodabs :
      |∏ i : Fin n, A i (σ i)| = |A b (σ b)| := by
    calc
      |∏ i : Fin n, A i (σ i)| =
          ∏ i : Fin n, |A i (σ i)| := by
        exact Finset.abs_prod _ _
      _ = ∏ i : Fin n, (if i = b then |A b (σ b)| else 1) := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases hib : i = b
        · subst i
          simp
        · simp [hib, hAabs i hib]
      _ = |A b (σ b)| := by
        rw [Fintype.prod_ite_eq_ite_exists
          (p := fun i : Fin n => i = b)
          (h := by
            intro i j hi hj
            exact hi.trans hj.symm)
          (a := |A b (σ b)|)]
        simp

  have hbranchAbs : |A b (σ b)| = 1 := by
    have h := hdetAbs
    rw [hdetEq, abs_mul] at h
    change |ε| * |∏ i : Fin n, A i (σ i)| = 1 at h
    rw [hεabs, hprodabs] at h
    simpa using h

  let c : Fin n := σ b

  have hcMle : M b c ≤ 2 := by
    have hle : M b c ≤ outDeg M b := by
      unfold outDeg
      exact Finset.single_le_sum (f := fun j => M b j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ c)
    rw [hbdeg] at hle
    exact hle

  have hcMge : (1 : ℤ) ≤ (M b c : ℤ) := by
    have h := (hAentry b c).1
    rw [hbranchAbs] at h
    exact h

  have hEvenbc : Even ((M b c : ℤ) - 1) := by
    have h := (hAentry b c).2
    rw [hbranchAbs] at h
    exact h

  obtain ⟨z, hz⟩ := hEvenbc

  have hMbcZ : (M b c : ℤ) = 1 := by
    have hleZ : (M b c : ℤ) ≤ 2 := by
      exact_mod_cast hcMle
    omega

  have hMbc : M b c = 1 := by
    exact_mod_cast hMbcZ

  let f' : Fin n → ℕ := fun j => if j = c then 0 else M b j

  have hsplit : outDeg M b = (∑ j : Fin n, f' j) + 1 := by
    unfold outDeg
    calc
      ∑ j : Fin n, M b j =
          ∑ j : Fin n,
            ((if j = c then 0 else M b j) +
              (if j = c then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hjc : j = c
        · subst j
          simp [hMbc]
        · simp [hjc]
      _ = (∑ j : Fin n, f' j) + 1 := by
        simp [f', Finset.sum_add_distrib]

  have hsumF' : (∑ j : Fin n, f' j) = 1 := by
    rw [hbdeg] at hsplit
    omega

  obtain ⟨d, hd, hdzero⟩ := rose_exists_one_of_sum_one f' hsumF'

  have hdc : d ≠ c := by
    intro h
    subst d
    simp [f'] at hd

  have hMbd : M b d = 1 := by
    simpa [f', hdc] using hd

  have hBzero :
      ∀ j : Fin n, j ≠ c → j ≠ d → M b j = 0 := by
    intro j hjc hjd
    have hz := hdzero j hjd
    simpa [f', hjc] using hz

  have hstep : ∀ i : Fin n, i ≠ b →
      ρ * v i = v (σ i) := by
    intro i hi
    have hsumrow :
        (∑ j : Fin n, (M i j : ℝ) * v j) = v (σ i) := by
      rw [Finset.sum_eq_single (σ i)]
      · simp [hMsel i hi]
      · intro j hj hji
        rw [hMzero i hi j hji]
        simp
      · intro hnot
        exact (hnot (Finset.mem_univ (σ i))).elim
    exact (hrowvec i).symm.trans hsumrow

  have hcd : c ≠ d := Ne.symm hdc

  have hbranchEq : ρ * v b = v c + v d := by
    have hzero :
        ∀ j ∈ (Finset.univ : Finset (Fin n)),
          j ∉ ({c, d} : Finset (Fin n)) →
            (M b j : ℝ) * v j = 0 := by
      intro j hj hnot
      have hjc : j ≠ c := by
        intro h
        exact hnot (by simp [h])
      have hjd : j ≠ d := by
        intro h
        exact hnot (by simp [h])
      rw [hBzero j hjc hjd]
      simp

    have hsumrow :
        (∑ j : Fin n, (M b j : ℝ) * v j) = v c + v d := by
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
        Finset.sum_pair hcd, hMbc, hMbd]
      simp

    exact (hrowvec b).symm.trans hsumrow

  have hwalk :
      ∀ (x : Fin n) (k : ℕ),
        0 < (M ^ k) x b → ∃ t : ℕ, (σ ^ t) x = b := by
    intro x k
    induction k generalizing x with
    | zero =>
        intro h
        by_cases hxb : x = b
        · exact ⟨0, by simp [hxb]⟩
        · simp [pow_zero, hxb] at h
    | succ k ih =>
        intro h
        by_cases hxb : x = b
        · exact ⟨0, by simp [hxb]⟩
        · obtain ⟨y, hxy, hyb⟩ := exists_first_edge M h
          have hy : y = σ x := by
            by_contra hne
            have hz := hMzero x hxb y hne
            omega
          rw [hy] at hyb
          obtain ⟨t, ht⟩ := ih (σ x) hyb
          refine ⟨t + 1, ?_⟩
          rw [pow_succ, Equiv.Perm.mul_apply]
          exact ht

  have hsame : ∀ x : Fin n, Equiv.Perm.SameCycle σ x b := by
    intro x
    obtain ⟨k, hk, hpos⟩ := isValid_pos_pow hM x b
    obtain ⟨t, ht⟩ := hwalk x k hpos
    exact ⟨(t : ℤ), by simpa using ht⟩

  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let z0 : Fin n := ⟨0, hn0⟩
  let z1 : Fin n := ⟨1, hn1⟩

  have hz01 : z0 ≠ z1 := by
    intro h
    have hh := congrArg Fin.val h
    simp [z0, z1] at hh

  have hexne : ∃ x : Fin n, x ≠ b := by
    by_cases hz : z0 = b
    · exact ⟨z1, by
        intro h
        exact hz01 (hz.trans h.symm)⟩
    · exact ⟨z0, hz⟩

  obtain ⟨x, hxb⟩ := hexne

  have hσb : σ b ≠ b := by
    intro hfix
    have hxeq : x = b :=
      Equiv.Perm.SameCycle.eq_of_right (hsame x) hfix
    exact hxb hxeq

  have hcycle : σ.IsCycle := by
    apply (Equiv.Perm.isCycle_iff_sameCycle hσb).2
    intro y
    constructor
    · intro hrel hfix
      have hfixb : σ b = b :=
        (Equiv.Perm.SameCycle.apply_eq_self_iff hrel).mpr hfix
      exact hσb hfixb
    · intro hy
      exact (hsame y).symm

  have hmove : ∀ y : Fin n, σ y ≠ y := by
    intro y hfix
    have hfixb : σ b = b :=
      (Equiv.Perm.SameCycle.apply_eq_self_iff (hsame y).symm).mpr hfix
    exact hσb hfixb

  have hsupp : σ.support = Finset.univ := by
    ext y
    simp [hmove y]

  have horder : orderOf σ = n := by
    calc
      orderOf σ = σ.support.card := hcycle.orderOf
      _ = n := by rw [hsupp]; simp

  have hnohit :
      ∀ j : ℕ, j + 1 < n → (σ ^ j) c ≠ b := by
    intro j hj hbad
    have hfix : (σ ^ (j + 1)) b = b := by
      calc
        (σ ^ (j + 1)) b = (σ ^ j * σ) b := by rw [pow_succ]
        _ = (σ ^ j) c := by simp [c, Equiv.Perm.mul_apply]
        _ = b := hbad
    have hone : σ ^ (j + 1) = 1 :=
      (hcycle.pow_eq_one_iff' hσb).2 hfix
    have hdiv : orderOf σ ∣ j + 1 :=
      orderOf_dvd_of_pow_eq_one hone
    have hnle : n ≤ j + 1 := by
      rw [← horder]
      exact Nat.le_of_dvd (by omega) hdiv
    omega

  obtain ⟨t, ht, htd⟩ := (hsame d).symm.exists_pow_eq'
  have htlt : t < n := by
    simpa [horder] using ht

  have htne : t ≠ 1 := by
    intro ht1
    have hσbd : σ b = d := by
      simpa [ht1] using htd
    exact hdc (by simpa [c] using hσbd.symm)

  have hcyclePow : σ ^ n = 1 := by
    simpa [horder] using (pow_orderOf_eq_one σ)

  have hback : (σ ^ (n - 1)) c = b := by
    calc
      (σ ^ (n - 1)) c = (σ ^ (n - 1)) (σ b) := by simp [c]
      _ = (σ ^ (n - 1) * σ) b := by simp [Equiv.Perm.mul_apply]
      _ = (σ ^ (n - 1 + 1)) b := by rw [← pow_succ]
      _ = (σ ^ n) b := by
        rw [show n - 1 + 1 = n by omega]
      _ = b := by rw [hcyclePow]; simp

  have hiter :
      ∀ m : ℕ, m ≤ n - 1 →
        v ((σ ^ m) c) = ρ ^ m * v c := by
    intro m
    induction m with
    | zero =>
        intro hm
        simp
    | succ m ih =>
        intro hm
        have hnot : (σ ^ m) c ≠ b := hnohit m (by omega)
        have hs := hstep ((σ ^ m) c) hnot
        calc
          v ((σ ^ (m + 1)) c) =
              v (σ ((σ ^ m) c)) := by
                simp [pow_succ', Equiv.Perm.mul_apply]
          _ = ρ * v ((σ ^ m) c) := hs.symm
          _ = ρ * (ρ ^ m * v c) := by rw [ih (by omega)]
          _ = ρ ^ (m + 1) * v c := by rw [pow_succ']; ring

  have hvb : v b = ρ ^ (n - 1) * v c := by
    simpa [hback] using hiter (n - 1) (by omega)

  have hρpowSucc : ρ ^ n = ρ * ρ ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]

  by_cases ht0 : t = 0
  · have hdb : d = b := by
      have h' : b = d := by simpa [ht0] using htd
      exact h'.symm

    have hmul :
        ρ ^ n * v c = (ρ ^ (n - 1) + 1) * v c := by
      calc
        ρ ^ n * v c = ρ * (ρ ^ (n - 1) * v c) := by
          rw [hρpowSucc]
          ring
        _ = ρ * v b := by rw [← hvb]
        _ = v c + v d := hbranchEq
        _ = (ρ ^ (n - 1) + 1) * v c := by
          rw [hdb, hvb]
          ring

    have hpow :
        ρ ^ n = ρ ^ (n - 1) + 1 :=
      mul_right_cancel₀ (ne_of_gt (hvpos c)) hmul

    refine ⟨n - 1, by omega, by omega, ?_⟩
    dsimp [ρ] at hpow
    exact hpow

  · have htge : 2 ≤ t := by omega

    have hdt : (σ ^ (t - 1)) c = d := by
      calc
        (σ ^ (t - 1)) c = (σ ^ (t - 1)) (σ b) := by simp [c]
        _ = (σ ^ (t - 1) * σ) b := by simp [Equiv.Perm.mul_apply]
        _ = (σ ^ ((t - 1) + 1)) b := by rw [← pow_succ]
        _ = (σ ^ t) b := by rw [show t - 1 + 1 = t by omega]
        _ = d := htd

    have hvd : v d = ρ ^ (t - 1) * v c := by
      simpa [hdt] using hiter (t - 1) (by omega)

    have hmul :
        ρ ^ n * v c = (ρ ^ (t - 1) + 1) * v c := by
      calc
        ρ ^ n * v c = ρ * (ρ ^ (n - 1) * v c) := by
          rw [hρpowSucc]
          ring
        _ = ρ * v b := by rw [← hvb]
        _ = v c + v d := hbranchEq
        _ = (ρ ^ (t - 1) + 1) * v c := by
          rw [hvd]
          ring

    have hpow :
        ρ ^ n = ρ ^ (t - 1) + 1 :=
      mul_right_cancel₀ (ne_of_gt (hvpos c)) hmul

    refine ⟨t - 1, by omega, by omega, ?_⟩
    dsimp [ρ] at hpow
    exact hpow

theorem rose_minimal_perron_root (hn : 3 ≤ n) (hM : IsValidRoseTransition n M) :
    RoseRoots.rosePerronRoot n hn ≤ perronRoot M hM.irreducible := by
  have hlow := entrySum_lower hM
  rcases Nat.lt_or_ge (n + 1) (matrixEntrySum M) with h | h
  · exact rose_large_entry_bound hn hM (by omega)
  · have heq : matrixEntrySum M = n + 1 := by omega
    obtain ⟨k, hk1, hkn, hpow⟩ := entrySum_succ_classification hn hM heq
    exact RoseRoots.rose_root_minimal hn hk1 hkn hM.expanding (by linarith)

end Lower

/-! ## The candidate matrix -/

def candidateMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j =>
    if i.val + 1 = n then (if j.val = 0 ∨ j.val = 1 then 1 else 0)
    else (if j.val = i.val + 1 then 1 else 0)

lemma candidate_apply_chain {n : ℕ} (i j : Fin n) (hi : i.val + 1 ≠ n) :
    candidateMatrix n i j = if j.val = i.val + 1 then 1 else 0 := by
  simp [candidateMatrix, hi]

lemma candidate_apply_last {n : ℕ} (i : Fin n) (hi : i.val + 1 = n) (j : Fin n) :
    candidateMatrix n i j = if j.val = 0 ∨ j.val = 1 then 1 else 0 := by
  simp [candidateMatrix, hi]

lemma candidate_not_mem {n : ℕ} (h0 : 0 < n) (h1 : 1 < n) (x : Fin n)
    (hx : x ∉ ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n))) : ¬ (x.val = 0 ∨ x.val = 1) := by
  intro h; apply hx; rcases h with h | h <;> simp [Fin.ext_iff, h]

def candidateInv (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i.val = 0 then ((if j.val + 1 = n then 1 else 0) - (if j.val = 0 then 1 else 0))
  else if j.val + 1 = i.val then 1 else 0

lemma candidate_outDeg_chain {n : ℕ} (i : Fin n) (hi : i.val + 1 ≠ n) :
    outDeg (candidateMatrix n) i = 1 := by
  have hlt : i.val + 1 < n := by have := i.isLt; omega
  unfold outDeg
  rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin n)]
  · rw [candidate_apply_chain i _ hi]; simp
  · intro j _ hj
    rw [candidate_apply_chain i j hi, ite_eq_right (fun h => hj (Fin.ext h))]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma candidate_outDeg_last {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : i.val + 1 = n) :
    outDeg (candidateMatrix n) i = 2 := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin n)),
      x ∉ ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) → candidateMatrix n i x = 0 := by
    intro x _ hx
    rw [candidate_apply_last i hi x, ite_eq_right (candidate_not_mem h0 h1 x hx)]
  unfold outDeg
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_pair hne,
    candidate_apply_last i hi, candidate_apply_last i hi]
  simp

section Candidate

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma candidate_entrySum (hn : 3 ≤ n) : matrixEntrySum (candidateMatrix n) = n + 1 := by
  have hrow : ∀ i : Fin n,
      outDeg (candidateMatrix n) i = 1 + (if i.val + 1 = n then 1 else 0) := by
    intro i
    by_cases hi : i.val + 1 = n
    · rw [candidate_outDeg_last hn i hi, ite_eq_left hi]
    · rw [candidate_outDeg_chain i hi, ite_eq_right hi]
  have hdef : matrixEntrySum (candidateMatrix n) = ∑ i, outDeg (candidateMatrix n) i := rfl
  have hcount : ∑ i : Fin n, (if i.val + 1 = n then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · have : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by show n - 1 + 1 = n; omega
      rw [ite_eq_left this]
    · intro j _ hj
      have : ¬ (j.val + 1 = n) := by
        intro h; apply hj; exact Fin.ext (by show j.val = n - 1; omega)
      rw [ite_eq_right this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdef, Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_add_distrib, hcount]
  simp

omit [NeZero n] in
lemma candidate_walk_chain (p : Fin n) :
    ∀ (t : ℕ) (q : Fin n), q.val = p.val + t → 0 < (candidateMatrix n ^ t) p q := by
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
    have hedge : 0 < candidateMatrix n ⟨p.val + t, hlt⟩ q := by
      rw [candidate_apply_chain _ _ hne]
      have : q.val = (⟨p.val + t, hlt⟩ : Fin n).val + 1 := by
        show q.val = p.val + t + 1; omega
      rw [ite_eq_left this]
      exact Nat.one_pos
    exact pos_pow_succ (candidateMatrix n) ih' hedge

omit [NeZero n] in
lemma candidate_reach (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k > 0, 0 < (candidateMatrix n ^ k) i j := by
  have hlast : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by show n - 1 + 1 = n; omega
  have h1 : 0 < (candidateMatrix n ^ (n - 1 - i.val)) i ⟨n - 1, by omega⟩ :=
    candidate_walk_chain i (n - 1 - i.val) ⟨n - 1, by omega⟩
      (by show n - 1 = i.val + (n - 1 - i.val); have := i.isLt; omega)
  have h2 : 0 < (candidateMatrix n ^ 1) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
    rw [pow_one, candidate_apply_last ⟨n - 1, by omega⟩ hlast ⟨0, by omega⟩]
    simp
  have h3 : 0 < (candidateMatrix n ^ j.val) ⟨0, by omega⟩ j :=
    candidate_walk_chain ⟨0, by omega⟩ j.val j (by show j.val = 0 + j.val; omega)
  exact ⟨(n - 1 - i.val) + 1 + j.val, by omega, pos_pow_add _ (pos_pow_add _ h1 h2) h3⟩

lemma candidate_irreducible (hn : 3 ≤ n) :
    ((candidateMatrix n).map (Nat.cast : ℕ → ℝ)).IsIrreducible :=
  (isIrreducible_nat_iff _).mpr (candidate_reach hn)

lemma candidate_eigenvector (hn : 3 ≤ n) :
    ((candidateMatrix n).map (Nat.cast : ℕ → ℝ)) *ᵥ
        (fun i : Fin n => (RoseRoots.rosePerronRoot n hn) ^ (i : ℕ)) =
      (RoseRoots.rosePerronRoot n hn) •
        (fun i : Fin n => (RoseRoots.rosePerronRoot n hn) ^ (i : ℕ)) := by
  obtain ⟨_, heq⟩ := RoseRoots.rose_matrix_perron_root n hn
  set r := RoseRoots.rosePerronRoot n hn with hr
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val + 1 = n
  · have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
    have hzero : ∀ x ∈ (Finset.univ : Finset (Fin n)),
        x ∉ ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) →
          ((candidateMatrix n i x : ℕ) : ℝ) * r ^ (x : ℕ) = 0 := by
      intro x _ hx
      rw [candidate_apply_last i hi x, ite_eq_right (candidate_not_mem h0 h1 x hx)]
      simp
    have hpow : r * r ^ (i : ℕ) = r ^ n := by rw [← pow_succ', hi]
    have hrn : r ^ n = r + 1 := by linarith
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_pair hne,
      candidate_apply_last i hi, candidate_apply_last i hi, hpow, hrn]
    simp
    ring
  · have hlt : i.val + 1 < n := by have := i.isLt; omega
    rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin n)]
    · have hc : (⟨i.val + 1, hlt⟩ : Fin n).val = i.val + 1 := rfl
      rw [candidate_apply_chain i _ hi, ite_eq_left hc]
      simp only [Nat.cast_one, one_mul]
      exact pow_succ' r i
    · intro j _ hj
      have hj' : ¬ (j.val = i.val + 1) := fun h => hj (Fin.ext h)
      rw [candidate_apply_chain i j hi, ite_eq_right hj']
      simp
    · intro h; exact absurd (Finset.mem_univ _) h

lemma candidate_perronRoot (hn : 3 ≤ n) :
    perronRoot (candidateMatrix n) (candidate_irreducible hn) =
      RoseRoots.rosePerronRoot n hn := by
  obtain ⟨hgt, _⟩ := RoseRoots.rose_matrix_perron_root n hn
  have hpos : 0 < RoseRoots.rosePerronRoot n hn := by linarith
  have hnn : ∀ i : Fin n, 0 ≤ (RoseRoots.rosePerronRoot n hn) ^ (i : ℕ) :=
    fun i => pow_nonneg hpos.le _
  have hne : (fun i : Fin n => (RoseRoots.rosePerronRoot n hn) ^ (i : ℕ)) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  exact (perronRoot_unique (candidateMatrix n) (candidate_irreducible hn) _ _ hnn hne
    (candidate_eigenvector hn)).symm

lemma candidate_abelianization (hn : 3 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, IsUnit A.det ∧
      ∀ i j, |A i j| ≤ ((candidateMatrix n) i j : ℤ) ∧
        Even (((candidateMatrix n) i j : ℤ) - |A i j|) := by
  refine ⟨(candidateMatrix n).map (Nat.cast : ℕ → ℤ), ?_, fun i j => by simp⟩
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have hx0 : ((⟨0, h0⟩ : Fin n) : ℕ) = 0 := rfl
  have hx1 : ((⟨1, h1⟩ : Fin n) : ℕ) = 1 := rfl
  have hAB : (candidateMatrix n).map (Nat.cast : ℕ → ℤ) * candidateInv n = 1 := by
    ext i k
    have hk := k.isLt
    have hik := i.isLt
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i.val + 1 = n
    · have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
      have hzero : ∀ x ∈ (Finset.univ : Finset (Fin n)),
          x ∉ ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) →
            ((candidateMatrix n).map (Nat.cast : ℕ → ℤ)) i x * candidateInv n x k = 0 := by
        intro x _ hx
        rw [Matrix.map_apply, candidate_apply_last i hi x,
          ite_eq_right (candidate_not_mem h0 h1 x hx)]
        simp
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_pair hne]
      simp only [Matrix.map_apply, candidate_apply_last i hi, candidateInv, Fin.ext_iff,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      split_ifs <;> norm_num at * <;> omega
    · have hlt : i.val + 1 < n := by omega
      have hx : ((⟨i.val + 1, hlt⟩ : Fin n) : ℕ) = i.val + 1 := rfl
      rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin n)]
      · simp only [Matrix.map_apply, candidate_apply_chain i _ hi, candidateInv, Fin.ext_iff,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        split_ifs <;> norm_num at * <;> omega
      · intro j _ hj
        have hj' : ¬ (j.val = i.val + 1) := fun h => hj (Fin.ext h)
        rw [Matrix.map_apply, candidate_apply_chain i j hi, ite_eq_right hj']
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
  have hdet : ((candidateMatrix n).map (Nat.cast : ℕ → ℤ)).det * (candidateInv n).det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact Int.isUnit_iff.mpr (Int.eq_one_or_neg_one_of_mul_eq_one hdet)

lemma candidate_valid (hn : 3 ≤ n) : IsValidRoseTransition n (candidateMatrix n) where
  irreducible := candidate_irreducible hn
  expanding := by
    rw [candidate_perronRoot hn]
    exact (RoseRoots.rose_matrix_perron_root n hn).1
  abelianization := candidate_abelianization hn

/-- The Rose theorem: the candidate is valid, attains `λ_n`, and no valid matrix does better. -/
theorem rose_theorem (hn : 3 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) ℕ, ∃ hM : IsValidRoseTransition n M,
      perronRoot M hM.irreducible = RoseRoots.rosePerronRoot n hn ∧
      ∀ (M' : Matrix (Fin n) (Fin n) ℕ) (hM' : IsValidRoseTransition n M'),
        perronRoot M hM.irreducible ≤ perronRoot M' hM'.irreducible :=
  ⟨candidateMatrix n, candidate_valid hn, candidate_perronRoot hn,
    fun _ hM' => (candidate_perronRoot hn).le.trans (rose_minimal_perron_root hn hM')⟩

end Candidate

end RoseTheorem

/-! # The Midas Conjecture for the `n`-rose -/

namespace TrainTrack

open RoseTheorem

section Rose

/-- The `n`-rose: one vertex, `n` loops. -/
abbrev rose (n : ℕ) : Graph where
  V := Unit
  E := Fin n
  src _ := ()
  tgt _ := ()

variable {n : ℕ}

instance [NeZero n] : Nonempty (rose n).E := ⟨(0 : Fin n)⟩

lemma rose_isPath (u w : (rose n).V) (l : List (rose n).Letter) : (rose n).IsPath u w l := by
  induction l generalizing u with
  | nil => exact Graph.isPath_nil.mpr rfl
  | cons a l ih => exact Graph.isPath_cons.mpr ⟨rfl, ih _⟩

lemma rose_boundary (c : (rose n).E → ℤ) : (rose n).boundary c = 0 := by
  ext v; simp [Graph.boundary]

lemma rose_cycles : (rose n).cycles = Set.univ :=
  Set.eq_univ_of_forall fun c => rose_boundary c

/-- On the rose, `IsValidTransition` is exactly `RoseTheorem.IsValidRoseTransition`. -/
theorem isValidTransition_rose_iff [NeZero n] (M : Matrix (Fin n) (Fin n) ℕ) :
    IsValidTransition (rose n) M ↔ IsValidRoseTransition n M := by
  constructor
  · rintro ⟨hirr, hexp, φ, A, hbd, -, hbij⟩
    refine ⟨hirr, hexp, A, ?_, hbd⟩
    rw [rose_cycles] at hbij
    have hsurj : Function.Surjective (fun c : Fin n → ℤ => c ᵥ* A) :=
      Set.surjOn_univ.mp hbij.surjOn
    exact (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.vecMul_surjective_iff_isUnit.mp hsurj)
  · rintro ⟨hirr, hexp, A, hdet, hbd⟩
    refine ⟨hirr, hexp, id, A, hbd, fun e => by simp [rose_boundary], ?_⟩
    rw [rose_cycles]
    have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
    refine Set.bijOn_univ.mpr ⟨?_, Matrix.vecMul_surjective_iff_isUnit.mpr hunit⟩
    intro c d hcd
    have := congrArg (fun v => v ᵥ* A⁻¹) hcd
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hdet] using this

/-! ### Rose maps are free group endomorphisms -/

/-- The endomorphism of `F_n` induced by a graph map of the rose. -/
def roseHom (f : GraphMap (rose n)) : FreeGroup (rose n).E →* FreeGroup (rose n).E :=
  FreeGroup.lift fun i => FreeGroup.mk (f.emap i)

lemma rose_mk_mapPath (f : GraphMap (rose n)) (l : List (rose n).Letter) :
    FreeGroup.mk (f.mapPath l) = roseHom f (FreeGroup.mk l) := by
  induction l with
  | nil => simp [GraphMap.mapPath_nil, ← FreeGroup.one_eq_mk]
  | cons a l ih =>
    rw [GraphMap.mapPath_cons, ← FreeGroup.mul_mk, ih, Graph.mk_cons_eq, map_mul]
    congr 1
    rcases a with ⟨x, b⟩
    cases b
    · simp [GraphMap.letterImage, roseHom, ← FreeGroup.inv_mk, FreeGroup.mk_eq_inv_of]
    · simp [GraphMap.letterImage, roseHom, FreeGroup.mk_eq_of]

lemma rose_reduce_mapPath (f : GraphMap (rose n)) (l : List (rose n).Letter) :
    FreeGroup.reduce (f.mapPath l) = (roseHom f (FreeGroup.mk l)).toWord := by
  rw [← rose_mk_mapPath, FreeGroup.toWord_mk]

/-- **Rose bridge.** A graph map of the rose is a homotopy equivalence iff the induced
endomorphism of `F_n` is an automorphism. -/
theorem rose_isHomotopyEquiv_iff (f : GraphMap (rose n)) :
    f.IsHomotopyEquiv ↔ Function.Bijective (roseHom f) := by
  have hset : ∀ u w : (rose n).V,
      {l : List (rose n).Letter | (rose n).IsPath u w l ∧ FreeGroup.IsReduced l} =
        {l | FreeGroup.IsReduced l} :=
    fun u w => Set.ext fun l => by simp [rose_isPath u w l]
  have hred : ∀ {l : List (rose n).Letter}, FreeGroup.IsReduced l →
      (FreeGroup.mk l).toWord = l := fun h => by rw [FreeGroup.toWord_mk, h.reduce_eq]
  have hg := rose_reduce_mapPath f
  constructor
  · intro hf
    have hb := hf () ()
    simp only [hset] at hb
    constructor
    · intro x y hxy
      have := hb.injOn
        (show x.toWord ∈ {l : List (rose n).Letter | FreeGroup.IsReduced l} from
          FreeGroup.isReduced_toWord)
        (show y.toWord ∈ {l : List (rose n).Letter | FreeGroup.IsReduced l} from
          FreeGroup.isReduced_toWord)
        (by simp only [hg, FreeGroup.mk_toWord, hxy])
      exact FreeGroup.toWord_injective this
    · intro y
      obtain ⟨l, -, hly⟩ := hb.surjOn
        (show y.toWord ∈ {l : List (rose n).Letter | FreeGroup.IsReduced l} from
          FreeGroup.isReduced_toWord)
      simp only [hg] at hly
      exact ⟨FreeGroup.mk l, FreeGroup.toWord_injective hly⟩
  · intro hbij u w
    simp only [hset]
    refine ⟨fun l _ => ?_, fun l₁ h₁ l₂ h₂ h => ?_, fun l hl => ?_⟩
    · show FreeGroup.IsReduced (FreeGroup.reduce (f.mapPath l))
      rw [hg]; exact FreeGroup.isReduced_toWord
    · simp only [hg] at h
      have h' := hbij.1 (FreeGroup.toWord_injective h)
      calc l₁ = (FreeGroup.mk l₁).toWord := (hred h₁).symm
        _ = (FreeGroup.mk l₂).toWord := by rw [h']
        _ = l₂ := hred h₂
    · obtain ⟨x, hx⟩ := hbij.2 (FreeGroup.mk l)
      refine ⟨x.toWord, FreeGroup.isReduced_toWord, ?_⟩
      simp only [hg, FreeGroup.mk_toWord, hx]
      exact hred hl

/-- On the rose, honest homotopy equivalences have valid transition matrices: the general
`GraphMap.isValidTransition_of_homotopyEquiv` (via `GraphMap.cycles_bijOn`), read through
`isValidTransition_rose_iff`. -/
theorem rose_isValid_of_homotopyEquiv [NeZero n] (f : GraphMap (rose n))
    (hf : f.IsHomotopyEquiv)
    (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (hexp : 1 < perronRoot f.transitionMatrix hirr) :
    IsValidRoseTransition n f.transitionMatrix :=
  (isValidTransition_rose_iff _).mp (f.isValidTransition_of_homotopyEquiv hf hirr hexp)

/-! ### The minimizer `e₀ ↦ e₁ ↦ ⋯ ↦ eₙ₋₁ ↦ e₀e₁` -/

/-- The candidate map: `eᵢ ↦ eᵢ₊₁` for `i < n - 1`, and `eₙ₋₁ ↦ e₀ e₁`. -/
def candidateMap (n : ℕ) (hn : 3 ≤ n) : GraphMap (rose n) where
  vmap := id
  emap i :=
    if h : i.val + 1 = n then [(⟨0, by omega⟩, true), (⟨1, by omega⟩, true)]
    else [(⟨i.val + 1, by have := i.isLt; omega⟩, true)]
  isPath _ := rose_isPath _ _ _
  ne_nil i := by split_ifs <;> simp
  isReduced i := isReduced_of_forall_snd (by split_ifs <;> simp)

variable (hn : 3 ≤ n)
include hn

lemma candidateMap_positive : ∀ e, ∀ a ∈ (candidateMap n hn).emap e, a.2 = true := by
  intro e a ha
  simp only [candidateMap] at ha
  split_ifs at ha <;> simp at ha <;> rcases ha with rfl | rfl <;> rfl

lemma candidateMap_transitionMatrix :
    (candidateMap n hn).transitionMatrix = candidateMatrix n := by
  ext i j
  simp only [GraphMap.transitionMatrix, candidateMap, candidateMatrix]
  by_cases h : i.val + 1 = n
  · simp only [h, dite_eq_left, ite_true]
    simp [List.countP_cons, Fin.ext_iff]
    split_ifs <;> omega
  · simp only [h, dite_eq_right, ite_false, not_false_eq_true]
    simp [List.countP_cons, Fin.ext_iff]
    split_ifs <;> omega

lemma candidateHom_last (i : (rose n).E) (h : i.val + 1 = n) :
    roseHom (candidateMap n hn) (FreeGroup.of i) =
      FreeGroup.of (⟨0, by omega⟩ : (rose n).E) * FreeGroup.of (⟨1, by omega⟩ : (rose n).E) := by
  simp only [roseHom, FreeGroup.lift_apply_of, candidateMap]
  rw [dite_eq_left h, ← FreeGroup.mk_eq_of, ← FreeGroup.mk_eq_of, FreeGroup.mul_mk]
  rfl

lemma candidateHom_lt (i : (rose n).E) (h : i.val + 1 ≠ n) :
    roseHom (candidateMap n hn) (FreeGroup.of i) =
      FreeGroup.of (⟨i.val + 1, by have := i.isLt; omega⟩ : (rose n).E) := by
  simp only [roseHom, FreeGroup.lift_apply_of, candidateMap]
  rw [dite_eq_right h]
  rfl

lemma candidateHom_zero :
    roseHom (candidateMap n hn) (FreeGroup.of (⟨0, by omega⟩ : (rose n).E)) =
      FreeGroup.of (⟨1, by omega⟩ : (rose n).E) := by
  rw [candidateHom_lt hn _ (by show 0 + 1 ≠ n; omega)]

/-- Inverse of the candidate: `eⱼ ↦ eⱼ₋₁` for `j ≥ 1`, and `e₀ ↦ eₙ₋₁ e₀⁻¹`. -/
def candidateInvHom : FreeGroup (rose n).E →* FreeGroup (rose n).E :=
  FreeGroup.lift fun j =>
    if h : j.val = 0 then
      FreeGroup.of (⟨n - 1, by omega⟩ : (rose n).E) *
        (FreeGroup.of (⟨0, by omega⟩ : (rose n).E))⁻¹
    else FreeGroup.of (⟨j.val - 1, by have := j.isLt; omega⟩ : (rose n).E)

lemma candidateInv_zero (j : (rose n).E) (h : j.val = 0) :
    candidateInvHom hn (FreeGroup.of j) =
      FreeGroup.of (⟨n - 1, by omega⟩ : (rose n).E) *
        (FreeGroup.of (⟨0, by omega⟩ : (rose n).E))⁻¹ := by
  simp only [candidateInvHom, FreeGroup.lift_apply_of]
  rw [dite_eq_left h]

lemma candidateInv_pos (j : (rose n).E) (h : j.val ≠ 0) :
    candidateInvHom hn (FreeGroup.of j) =
      FreeGroup.of (⟨j.val - 1, by have := j.isLt; omega⟩ : (rose n).E) := by
  simp only [candidateInvHom, FreeGroup.lift_apply_of]
  rw [dite_eq_right h]

lemma candidateInv_one :
    candidateInvHom hn (FreeGroup.of (⟨1, by omega⟩ : (rose n).E)) =
      FreeGroup.of (⟨0, by omega⟩ : (rose n).E) := by
  rw [candidateInv_pos hn _ (by show 1 ≠ 0; omega)]
  rfl

lemma candidate_bijective : Function.Bijective (roseHom (candidateMap n hn)) := by
  have hof : ∀ {a b : (rose n).E}, a.val = b.val → FreeGroup.of a = FreeGroup.of b :=
    fun h => congrArg _ (Fin.ext h)
  have hleft : (candidateInvHom hn).comp (roseHom (candidateMap n hn)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    have hi := i.isLt
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    by_cases h : i.val + 1 = n
    · rw [candidateHom_last hn i h, map_mul, candidateInv_zero hn ⟨0, by omega⟩ rfl,
        candidateInv_one hn, inv_mul_cancel_right]
      exact hof (show n - 1 = i.val by omega)
    · rw [candidateHom_lt hn i h,
        candidateInv_pos hn ⟨i.val + 1, by omega⟩ (by show i.val + 1 ≠ 0; omega)]
      exact hof (show i.val + 1 - 1 = i.val by omega)
  have hright : (roseHom (candidateMap n hn)).comp (candidateInvHom hn) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    have hj := j.isLt
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    by_cases h : j.val = 0
    · rw [candidateInv_zero hn j h, map_mul, map_inv,
        candidateHom_last hn ⟨n - 1, by omega⟩ (by show n - 1 + 1 = n; omega),
        candidateHom_zero hn, mul_inv_cancel_right]
      exact hof (show 0 = j.val by omega)
    · rw [candidateInv_pos hn j h,
        candidateHom_lt hn ⟨j.val - 1, by omega⟩ (by show j.val - 1 + 1 ≠ n; omega)]
      exact hof (show j.val - 1 + 1 = j.val by omega)
  refine ⟨fun x y hxy => ?_, fun y => ⟨candidateInvHom hn y, ?_⟩⟩
  · have := congrArg (candidateInvHom hn) hxy
    rwa [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hleft, MonoidHom.id_apply,
      MonoidHom.id_apply] at this
  · rw [← MonoidHom.comp_apply, hright, MonoidHom.id_apply]

lemma candidateMap_irreducible :
    ((candidateMap n hn).transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [candidateMap_transitionMatrix hn]
  have : NeZero n := ⟨by omega⟩
  exact candidate_irreducible hn

lemma candidateMap_stretch [NeZero n] :
    perronRoot (candidateMap n hn).transitionMatrix (candidateMap_irreducible hn) =
      RoseRoots.rosePerronRoot n hn := by
  rw [perronRoot_congr (candidateMap_transitionMatrix hn)]
  exact candidate_perronRoot hn

/-- The candidate is an honest irreducible expanding train track automorphism of the rose. -/
theorem candidateMap_irreducibleTrainTrack [NeZero n] :
    (candidateMap n hn).IsIrreducibleTrainTrack where
  homotopyEquiv := (rose_isHomotopyEquiv_iff _).mpr (candidate_bijective hn)
  trainTrack := (candidateMap n hn).isTrainTrack_of_positive (candidateMap_positive hn)
  irreducible := candidateMap_irreducible hn
  expanding := by
    rw [candidateMap_stretch hn]
    exact (RoseRoots.rose_matrix_perron_root n hn).1

omit hn in
lemma card_rose : Fintype.card (rose n).E = n := Fintype.card_fin n

/-- **The Midas Conjecture holds for the `n`-rose, `n ≥ 3`.** -/
theorem midas_rose [NeZero n] : MidasConjecture (rose n) := by
  intro _
  refine ⟨candidateMap n hn, candidateMap_irreducibleTrainTrack hn, ?_, ?_⟩
  · intro g hg
    rw [candidateMap_transitionMatrix hn, candidate_entrySum hn]
    have := card_succ_le_entrySum g.transitionMatrix hg.irreducible hg.expanding
    rwa [card_rose] at this
  · intro g hg
    have hval := rose_isValid_of_homotopyEquiv g hg.homotopyEquiv hg.irreducible hg.expanding
    calc (candidateMap n hn).stretchFactor _ = RoseRoots.rosePerronRoot n hn :=
          candidateMap_stretch hn
      _ ≤ perronRoot g.transitionMatrix hval.irreducible := rose_minimal_perron_root hn hval
      _ = g.stretchFactor hg := rfl

/-- The matrix-level Midas Conjecture for the `n`-rose, `n ≥ 3`: over train track transition
matrices (`IsTrainTrackTransition`), the candidate matrix minimizes both entry sum and Perron root. -/
theorem midasMatrix_rose [NeZero n] : MidasConjectureMatrix (rose n) :=
  midasConjectureMatrix_of_midasConjecture (midas_rose hn)

end Rose

end TrainTrack
