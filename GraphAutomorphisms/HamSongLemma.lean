import Irreducible

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- Proof follows from Lemma 3.1 in
"The minimum dilatation of pseudo-Anosov 5-braids"
by Ji-Young Ham & Won Taek Song (2005). -/

/-- Total entry sum of a square ℕ matrix. -/
def matrixEntrySum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℕ) : ℕ :=
  ∑ i : ι, ∑ j : ι, A i j

def outDeg (A : Matrix ι ι ℕ) (i : ι) : ℕ := ∑ j, A i j

lemma walks_succ (A : Matrix ι ι ℕ) (p : ι) (k : ℕ) :
    ∑ j, (A ^ (k + 1)) p j = ∑ i, (A ^ k) p i * outDeg A i := by
  rw [pow_succ A k]
  simp only [Matrix.mul_apply, outDeg, Finset.mul_sum]
  exact Finset.sum_comm
lemma walks_eq (A : Matrix ι ι ℕ) (p : ι) (n : ℕ) :
    (∑ j, (A ^ n) p j : ℤ) =
      1 + ∑ i, ((outDeg A i : ℤ) - 1) * ∑ k ∈ Finset.range n, ((A ^ k) p i : ℤ) := by
  induction n with
  | zero =>
    simp [Matrix.one_apply, Finset.sum_ite_eq]
  | succ n ih =>
    have h := walks_succ A p n
    have hz : (∑ j, ((A ^ (n + 1)) p j : ℤ)) =
        ∑ i, ((A ^ n) p i : ℤ) * (outDeg A i : ℤ) := by
      exact_mod_cast h
    have hsplit : ∑ i, ((outDeg A i : ℤ) - 1) * ∑ k ∈ Finset.range (n + 1), ((A ^ k) p i : ℤ)
        = ∑ i, ((outDeg A i : ℤ) - 1) * ∑ k ∈ Finset.range n, ((A ^ k) p i : ℤ)
          + ∑ i, ((outDeg A i : ℤ) - 1) * ((A ^ n) p i : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ, mul_add]
    have hdiff : ∑ i, ((outDeg A i : ℤ) - 1) * ((A ^ n) p i : ℤ)
        = ∑ i, ((A ^ n) p i : ℤ) * (outDeg A i : ℤ) - ∑ i, ((A ^ n) p i : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hz, hsplit, hdiff]
    linarith [ih]
lemma pos_pow_succ (A : Matrix ι ι ℕ) {p i j : ι} {m : ℕ}
    (h1 : 0 < (A ^ m) p i) (h2 : 0 < A i j) : 0 < (A ^ (m + 1)) p j := by
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.sum_pos' (fun l _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, Nat.mul_pos h1 h2⟩
lemma exists_last_edge (A : Matrix ι ι ℕ) {p j : ι} {t : ℕ}
    (h : 0 < (A ^ (t + 1)) p j) : ∃ l, 0 < (A ^ t) p l ∧ 0 < A l j := by
  rw [pow_succ, Matrix.mul_apply] at h
  have hne := h.ne'
  rw [Ne, Finset.sum_eq_zero_iff] at hne
  push Not at hne
  obtain ⟨l, _, hl⟩ := hne
  exact ⟨l, Nat.pos_of_ne_zero (left_ne_zero_of_mul hl),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul hl)⟩
lemma exists_first_edge (A : Matrix ι ι ℕ) {i j : ι} {t : ℕ}
    (h : 0 < (A ^ (t + 1)) i j) : ∃ l, 0 < A i l ∧ 0 < (A ^ t) l j := by
  rw [pow_succ', Matrix.mul_apply] at h
  have hne := h.ne'
  rw [Ne, Finset.sum_eq_zero_iff] at hne
  push Not at hne
  obtain ⟨l, _, hl⟩ := hne
  exact ⟨l, Nat.pos_of_ne_zero (left_ne_zero_of_mul hl),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul hl)⟩

lemma one_le_outDeg (A : Matrix ι ι ℕ) (hA : ∀ i j, ∃ k > 0, 0 < (A ^ k) i j) (i : ι) :
    1 ≤ outDeg A i := by
  obtain ⟨k, hk, hpos⟩ := hA i i
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l, hl, -⟩ := exists_first_edge A hpos
  have h2 : A i l ≤ ∑ j, A i j :=
    Finset.single_le_sum (f := fun j => A i j) (fun j _ => Nat.zero_le _) (Finset.mem_univ l)
  exact le_trans (Nat.succ_le_of_lt hl) h2

open Classical in
noncomputable def reachSet (A : Matrix ι ι ℕ) (p : ι) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun j => ∃ m ≤ k, 0 < (A ^ m) p j

lemma mem_reachSet {A : Matrix ι ι ℕ} {p j : ι} {k : ℕ} :
    j ∈ reachSet A p k ↔ ∃ m ≤ k, 0 < (A ^ m) p j := by
  simp [reachSet]
lemma reachSet_mono (A : Matrix ι ι ℕ) (p : ι) {k l : ℕ} (h : k ≤ l) :
    reachSet A p k ⊆ reachSet A p l := by
  intro j hj
  rw [mem_reachSet] at hj ⊢
  obtain ⟨m, hm, hpos⟩ := hj
  exact ⟨m, le_trans hm h, hpos⟩
lemma reachSet_grow [Nonempty ι] (A : Matrix ι ι ℕ)
    (hA : ∀ i j, ∃ k > 0, 0 < (A ^ k) i j) (p : ι) (k : ℕ) :
    reachSet A p k = Finset.univ ∨ k + 1 ≤ (reachSet A p k).card := by
  induction k with
  | zero =>
    right
    have hp : p ∈ reachSet A p 0 := by
      rw [mem_reachSet]
      exact ⟨0, le_refl 0, by simp⟩
    have := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  | succ k ih =>
    by_cases hfull : reachSet A p k = Finset.univ
    · left
      exact Finset.eq_univ_of_forall fun j =>
        reachSet_mono A p (Nat.le_add_right k 1) (by rw [hfull]; exact Finset.mem_univ j)
    · right
      rcases ih with h | h
      · exact absurd h hfull
      · have hsub : reachSet A p k ⊆ reachSet A p (k + 1) :=
          reachSet_mono A p (Nat.le_add_right k 1)
        have hne : reachSet A p k ≠ reachSet A p (k + 1) := by
          intro heq
          apply hfull
          -- if the set stops growing, it is closed under taking edges
          have hclosed : ∀ x ∈ reachSet A p k, ∀ y, 0 < A x y → y ∈ reachSet A p k := by
            intro x hx y hxy
            rw [mem_reachSet] at hx
            obtain ⟨m, hm, hpos⟩ := hx
            have hy : y ∈ reachSet A p (k + 1) := by
              rw [mem_reachSet]
              exact ⟨m + 1, by omega, pos_pow_succ A hpos hxy⟩
            rw [heq]
            exact hy
          have hall : ∀ t y, 0 < (A ^ t) p y → y ∈ reachSet A p k := by
            intro t
            induction t with
            | zero =>
              intro y hy
              rw [mem_reachSet]
              exact ⟨0, Nat.zero_le _, hy⟩
            | succ t iht =>
              intro y hy
              obtain ⟨l, hl1, hl2⟩ := exists_last_edge A hy
              exact hclosed l (iht l hl1) y hl2
          refine Finset.eq_univ_of_forall fun y => ?_
          obtain ⟨t, -, ht⟩ := hA p y
          exact hall t y ht
        have hlt : reachSet A p k ⊂ reachSet A p (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have := Finset.card_lt_card hlt
        omega
lemma reach_within [Nonempty ι] (A : Matrix ι ι ℕ)
    (hA : ∀ i j, ∃ k > 0, 0 < (A ^ k) i j) (p i : ι) :
    ∃ k < Fintype.card ι, 0 < (A ^ k) p i := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hfull : reachSet A p (Fintype.card ι - 1) = Finset.univ := by
    rcases reachSet_grow A hA p (Fintype.card ι - 1) with h | h
    · exact h
    · apply Finset.eq_univ_of_card
      have := Finset.card_le_univ (reachSet A p (Fintype.card ι - 1))
      omega
  have hi : i ∈ reachSet A p (Fintype.card ι - 1) := by
    rw [hfull]; exact Finset.mem_univ i
  rw [mem_reachSet] at hi
  obtain ⟨m, hm, hmpos⟩ := hi
  exact ⟨m, by omega, hmpos⟩
lemma entrySum_le_walks [Nonempty ι] (A : Matrix ι ι ℕ)
    (hA : ∀ i j, ∃ k > 0, 0 < (A ^ k) i j) (p : ι) :
    (matrixEntrySum A : ℤ) - (Fintype.card ι - 1) ≤ ∑ j, (A ^ Fintype.card ι) p j := by
  have hid := walks_eq A p (Fintype.card ι)
  have hN : ∀ i, (1 : ℤ) ≤ ∑ k ∈ Finset.range (Fintype.card ι), ((A ^ k) p i : ℤ) := by
    intro i
    obtain ⟨k, hk, hpos⟩ := reach_within A hA p i
    calc (1 : ℤ) ≤ ((A ^ k) p i : ℤ) := by exact_mod_cast hpos
      _ ≤ ∑ k ∈ Finset.range (Fintype.card ι), ((A ^ k) p i : ℤ) :=
          Finset.single_le_sum (f := fun k => ((A ^ k) p i : ℤ))
            (fun k _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
  have hcoef : ∀ i, (0 : ℤ) ≤ (outDeg A i : ℤ) - 1 := by
    intro i
    have := one_le_outDeg A hA i
    omega
  have hsum : ∑ i, ((outDeg A i : ℤ) - 1) ≤
      ∑ i, ((outDeg A i : ℤ) - 1) * ∑ k ∈ Finset.range (Fintype.card ι), ((A ^ k) p i : ℤ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((outDeg A i : ℤ) - 1) = ((outDeg A i : ℤ) - 1) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hN i) (hcoef i)
  have hentry : (matrixEntrySum A : ℤ) = ∑ i, (outDeg A i : ℤ) := by
    simp [matrixEntrySum, outDeg]
  have hcard : ∑ i : ι, ((outDeg A i : ℤ) - 1) = (matrixEntrySum A : ℤ) - Fintype.card ι := by
    rw [Finset.sum_sub_distrib, hentry]
    simp
  push_cast
  linarith [hid, hsum, hcard]

lemma mulVec_pow_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (r : ℝ) (v : ι → ℝ) (h : M *ᵥ v = r • v) (n : ℕ) :
    (M ^ n) *ᵥ v = (r ^ n) • v := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : M ^ (k + 1) = M ^ k * M := pow_succ M k
    have h2 : r ^ (k + 1) = r ^ k * r := pow_succ r k
    rw [h1, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, h2, mul_comm]
lemma entries_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) : ∀ i j, 0 ≤ (M ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)
lemma row_sum_le_of_min {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hMv : M *ᵥ v = r • v) {p : ι} (hp : ∀ j, v p ≤ v j) :
    ∑ j, M p j ≤ r := by
  have hp_eq : ∑ j, M p j * v j = r * v p := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hMv p
  have hle : (∑ j, M p j) * v p ≤ r * v p := by
    calc (∑ j, M p j) * v p = ∑ j, M p j * v p := by rw [Finset.sum_mul]
      _ ≤ ∑ j, M p j * v j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j) (hM p j)
      _ = r * v p := hp_eq
  by_contra hlt
  push Not at hlt
  nlinarith [hv p, hle, hlt]
lemma exists_row_sum_pow_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {r : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hMv : M *ᵥ v = r • v) (n : ℕ) :
    ∃ p : ι, ∑ j, (M ^ n) p j ≤ r ^ n := by
  obtain ⟨p, -, hp_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset ι) v Finset.univ_nonempty
  exact ⟨p, row_sum_le_of_min (entries_pow_nonneg hM n) hv
    (mulVec_pow_eigen M r v hMv n) (fun j => hp_min j (Finset.mem_univ j))⟩
lemma row_sum_pow_card_le_perron_pow {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    ∃ p : ι, (∑ j : ι, (((A.map (Nat.cast : ℕ → ℝ)) ^ Fintype.card ι) p j)) ≤
      (perronRoot A hA) ^ Fintype.card ι := by
  obtain ⟨v, _, _, hv, _, hAv, _, _⟩ := perronRoot_spec A hA
  exact exists_row_sum_pow_le (map_cast_nonneg A) hv hAv (Fintype.card ι)

lemma Ham_Song {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    (matrixEntrySum A : ℝ) - (Fintype.card ι - 1) ≤
      (perronRoot A hA) ^ Fintype.card ι := by
  -- irreducibility, restated for the ℕ matrix
  have hA' := (isIrreducible_nat_iff A).mp hA
  -- the algebraic half gives a row `p` with row sum ≤ r ^ n
  obtain ⟨p, hp⟩ := row_sum_pow_card_le_perron_pow A hA
  -- the combinatorial half gives the lower bound for that same row
  have h4 := entrySum_le_walks A hA' p
  have h6 : (matrixEntrySum A : ℝ) - (Fintype.card ι - 1) ≤
      ∑ j, (((A.map (Nat.cast : ℕ → ℝ)) ^ Fintype.card ι) p j) := by
    rw [map_cast_pow]
    simp only [Matrix.map_apply]
    exact_mod_cast h4
  exact le_trans h6 hp
