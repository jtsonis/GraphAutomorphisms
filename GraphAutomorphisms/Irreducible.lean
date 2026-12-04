import PerronFrobenius

open Matrix

/-!
# Irreducible `ℕ`-matrices

A transition matrix `A : Matrix ι ι ℕ` is called irreducible when its real cast
`A.map (Nat.cast : ℕ → ℝ)` is `Matrix.IsIrreducible`. This file collects the API used by
`HamSongLemma`, `TrainTrack` and `RoseTheorem` for such matrices.

## Main definitions

* `perronRoot`: the Perron root of an irreducible `ℕ`-matrix (the `r` chosen in
  `perron_frobenius_nat`)

## Main results

* `isIrreducible_nat_iff`: irreducibility of the real cast is the walk condition
  `∀ i j, ∃ k > 0, 0 < (A ^ k) i j` on the `ℕ`-matrix itself
* `perronRoot_spec`, `perronRoot_unique`, `perronRoot_congr`
-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Casting `ℕ`-matrices to `ℝ` -/

lemma map_cast_nonneg (A : Matrix ι ι ℕ) : ∀ i j, 0 ≤ (A.map (Nat.cast : ℕ → ℝ)) i j :=
  fun i j => by rw [Matrix.map_apply]; exact Nat.cast_nonneg _

lemma map_cast_pow (A : Matrix ι ι ℕ) (k : ℕ) :
    (A.map (Nat.cast : ℕ → ℝ)) ^ k = (A ^ k).map (Nat.cast : ℕ → ℝ) := by
  have := map_pow (Nat.castRingHom ℝ).mapMatrix A k
  simpa [RingHom.mapMatrix_apply] using this.symm

/-- Concatenating a walk of length `a` from `p` to `r` with a walk of length `b` from `r`
to `q`. -/
lemma pos_pow_add (A : Matrix ι ι ℕ)
    {p r q : ι} {a b : ℕ} (h1 : 0 < (A ^ a) p r) (h2 : 0 < (A ^ b) r q) :
    0 < (A ^ (a + b)) p q := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos' (fun l _ => Nat.zero_le _) ⟨r, Finset.mem_univ r, Nat.mul_pos h1 h2⟩

/-! ## Irreducibility -/

/-- Irreducibility of the real cast of an `ℕ`-matrix, stated on the `ℕ`-matrix. -/
lemma isIrreducible_nat_iff (A : Matrix ι ι ℕ) :
    (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible ↔ ∀ i j, ∃ k > 0, 0 < (A ^ k) i j := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (map_cast_nonneg A)]
  simp only [map_cast_pow, Matrix.map_apply, Nat.cast_pos]

/-! ## The Perron root -/

section Perron

variable [Nonempty ι]

/-- Perron root of an `ℕ`-matrix whose real cast is irreducible
(the `r` chosen in `perron_frobenius_nat`). -/
noncomputable def perronRoot (A : Matrix ι ι ℕ)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) : ℝ :=
  (perron_frobenius_nat A hA).choose

/-- The defining properties of `perronRoot` (the body of `HasPerronFrobenius`). -/
lemma perronRoot_spec (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    ∃ (v w : ι → ℝ), 0 < perronRoot A hA ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      (A.map (Nat.cast : ℕ → ℝ)) *ᵥ v = perronRoot A hA • v ∧
      (A.map (Nat.cast : ℕ → ℝ))ᵀ *ᵥ w = perronRoot A hA • w ∧
      (∀ (μ : ℂ) (z : ι → ℂ), z ≠ 0 →
        ((A.map (Nat.cast : ℕ → ℝ)).map (algebraMap ℝ ℂ)) *ᵥ z = μ • z →
          ‖μ‖ ≤ perronRoot A hA) ∧
      (∀ (x : ι → ℝ) (μ : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 →
        (A.map (Nat.cast : ℕ → ℝ)) *ᵥ x = μ • x → μ = perronRoot A hA) ∧
      (∀ u : ι → ℝ, (A.map (Nat.cast : ℕ → ℝ)) *ᵥ u = perronRoot A hA • u →
        ∃ c : ℝ, u = c • v) ∧
      (∀ (k : ℕ) (x : ι → ℝ),
        ((A.map (Nat.cast : ℕ → ℝ) - perronRoot A hA • (1 : Matrix ι ι ℝ)) ^ k) *ᵥ x = 0 →
          ∃ c : ℝ, x = c • v) :=
  (perron_frobenius_nat A hA).choose_spec

/-- Any nonnegative nonzero eigenvector has eigenvalue `perronRoot`. -/
lemma perronRoot_unique (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (x : ι → ℝ) (μ : ℝ) (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0)
    (h : (A.map (Nat.cast : ℕ → ℝ)) *ᵥ x = μ • x) :
    μ = perronRoot A hA := by
  obtain ⟨_, _, -, -, -, -, -, -, honly, -, -⟩ := perronRoot_spec A hA
  exact honly x μ hx hx0 h

/-- `perronRoot` only depends on the matrix (the irreducibility proof is irrelevant). -/
lemma perronRoot_congr {A B : Matrix ι ι ℕ} (h : A = B)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot A hA = perronRoot B (h ▸ hA) := by
  subst h; rfl

end Perron
