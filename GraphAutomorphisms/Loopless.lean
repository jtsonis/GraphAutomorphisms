import RoseTheorem
import Tetrahedron

open Matrix

/-!
# Loopless graphs: the rose bound and a Midas criterion

Let `G` be a graph with `n ≥ 3` edges and **no loops**, and let `μ_n` be the real root `> 1` of
`xⁿ − x − 1` (`RoseRoots.rosePerronRoot n`, the minimal stretch factor on the `n`-rose).

**Theorem (`loopless_rose_le_stretchFactor`).** Every irreducible expanding train track map of `G`
stretches by at least `μ_n`.

**Corollary (`midas_of_loopless`).** If `G` carries an irreducible expanding train track map with
entry sum `n + 1` and stretch factor `μ_n`, then the Midas Conjecture holds for `G`.

## Proof outline

* Entry sum `≥ n + 2`: Ham–Song gives `ρⁿ ≥ 3 > μ_n + 1 = μ_nⁿ` (`rose_le_perronRoot_of_large`).
* Entry sum `n + 1`: one row `b` has sum `2`, every other row is a single `1`. Without loops, a
  reduced edge path of length `2` cannot cross the same edge twice, so every entry is `≤ 1`
  (`transitionMatrix_le_one`). For such matrices (`rose_le_perronRoot_of_entrySum_succ`), let
  `d i` be the length of the shortest walk from `i` to `b` (`d i < n`), and put
  `x i = μ^(n - 1 - d i)`. Then `M x ≥ μ x`:
  - for `i ≠ b`, the unique successor `s` of `i` has `d s = d i - 1`, so `(M x) i = x s = μ x i`;
  - for `b`, with successors `p ≠ q`, not both `d p` and `d q` equal `n - 1` (otherwise following
    successors from `p` meets every value `0, …, n - 1`, so `d` is a bijection onto `Fin n`,
    contradicting `d p = d q`); hence `(M x) b ≥ x p + x q ≥ μ + 1 = μⁿ = μ x b`.
  The Collatz–Wielandt bound (`le_perronRoot_of_le_mulVec`) gives `μ ≤ ρ`.

The entry-`≤ 1` hypothesis is necessary at the matrix level: a Hamiltonian cycle with one doubled
arc has entry sum `n + 1` and Perron root `2^(1/n) < μ_n`. On a graph with loops this matrix can
occur (e.g. `e ↦ f f` for a loop `f`), which is why the rose needs its separate argument.
-/

namespace TrainTrack

namespace Loopless

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Large entry sum.** On any index type with `n ≥ 3` elements, an irreducible `ℕ`-matrix with
entry sum `≥ n + 2` has Perron root `≥ μ_n` (Ham–Song). -/
theorem rose_le_perronRoot_of_large (hn : 3 ≤ Fintype.card ι) (M : Matrix ι ι ℕ)
    (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (hsum : Fintype.card ι + 2 ≤ matrixEntrySum M) :
    RoseRoots.rosePerronRoot (Fintype.card ι) hn ≤ perronRoot M hM := by
  set n := Fintype.card ι
  obtain ⟨hgt, heq⟩ := RoseRoots.rose_matrix_perron_root n hn
  have hlt2 := RoseRoots.rose_lt_two hn
  have hHS := Ham_Song M hM
  have hsum' : (n : ℝ) + 2 ≤ (matrixEntrySum M : ℝ) := by exact_mod_cast hsum
  have h3 : (3 : ℝ) ≤ (perronRoot M hM) ^ n := by linarith
  obtain ⟨-, -, hρpos, -⟩ := perronRoot_spec M hM
  by_contra hlt
  have hpow : (perronRoot M hM) ^ n ≤ (RoseRoots.rosePerronRoot n hn) ^ n :=
    pow_le_pow_left₀ hρpos.le (not_le.mp hlt).le n
  linarith

omit [Nonempty ι] in
/-- The structure of an irreducible matrix with entry sum `n + 1`: one row of sum `2`, all other
rows of sum `1`. -/
lemma exists_row_two (M : Matrix ι ι ℕ) (hA : ∀ i j, ∃ k > 0, 0 < (M ^ k) i j)
    (hsum : matrixEntrySum M = Fintype.card ι + 1) :
    ∃ b, outDeg M b = 2 ∧ ∀ i, i ≠ b → outDeg M i = 1 := by
  have hdeg : ∀ i, 1 ≤ outDeg M i := fun i => one_le_outDeg M hA i
  have hdegsum : ∑ i, outDeg M i = Fintype.card ι + 1 := hsum
  have hδ : ∑ i, (outDeg M i - 1) = 1 := by
    have haux : ∑ i, (outDeg M i - 1) + Fintype.card ι = Fintype.card ι + 1 := by
      calc ∑ i, (outDeg M i - 1) + Fintype.card ι = ∑ i, ((outDeg M i - 1) + 1) := by
            rw [Finset.sum_add_distrib]; simp
        _ = ∑ i, outDeg M i :=
            Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hdeg i)
        _ = Fintype.card ι + 1 := hdegsum
    omega
  obtain ⟨b, hb, hz⟩ := RoseTheorem.rose_exists_one_of_sum_one (fun i => outDeg M i - 1) hδ
  have hb' : outDeg M b - 1 = 1 := hb
  refine ⟨b, by have := hdeg b; omega, fun i hi => ?_⟩
  have hi' : outDeg M i - 1 = 0 := hz i hi
  have := hdeg i
  omega

omit [Nonempty ι] in
/-- A row of sum `1` is a single `1`. -/
lemma exists_succ_of_outDeg_one (M : Matrix ι ι ℕ) {i : ι} (h : outDeg M i = 1) :
    ∃ s, M i s = 1 ∧ ∀ j, j ≠ s → M i j = 0 :=
  RoseTheorem.rose_exists_one_of_sum_one (fun j => M i j) h

omit [Nonempty ι] in
/-- A row of sum `2` with entries `≤ 1` has two distinct `1`s. -/
lemma exists_two_of_outDeg_two (M : Matrix ι ι ℕ) {b : ι} (h : outDeg M b = 2)
    (hle : ∀ j, M b j ≤ 1) : ∃ p q, p ≠ q ∧ M b p = 1 ∧ M b q = 1 := by
  have hex : ∃ p, 0 < M b p := by
    by_contra hne
    push Not at hne
    have : outDeg M b = 0 := Finset.sum_eq_zero fun j _ => by have := hne j; omega
    omega
  obtain ⟨p, hp⟩ := hex
  have hp1 : M b p = 1 := le_antisymm (hle p) hp
  let f : ι → ℕ := fun j => if j = p then 0 else M b j
  have hf : ∑ j, f j = 1 := by
    have hsplit : ∑ j, M b j = ∑ j, f j + M b p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      simp only [f, ite_true, zero_add]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    have : outDeg M b = ∑ j, M b j := rfl
    omega
  obtain ⟨q, hq, -⟩ := RoseTheorem.rose_exists_one_of_sum_one f hf
  have hqp : q ≠ p := by
    intro hqp
    simp [f, hqp] at hq
  refine ⟨p, q, hqp.symm, hp1, ?_⟩
  simpa [f, hqp] using hq

omit [Nonempty ι] in
/-- One step of a walk out of a row that is a single `1`. -/
lemma pow_succ_apply_of_succ (M : Matrix ι ι ℕ) {i s : ι} (hs : M i s = 1)
    (hz : ∀ j, j ≠ s → M i j = 0) (k : ℕ) (b : ι) : (M ^ (k + 1)) i b = (M ^ k) s b := by
  rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single s]
  · rw [hs, one_mul]
  · intro j _ hj
    rw [hz j hj, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- **Entry sum `n + 1` with entries `≤ 1`.** Such an irreducible matrix on an index type with
`n ≥ 3` elements has Perron root `≥ μ_n`. -/
theorem rose_le_perronRoot_of_entrySum_succ (hn : 3 ≤ Fintype.card ι) (M : Matrix ι ι ℕ)
    (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (hsum : matrixEntrySum M = Fintype.card ι + 1) (hle : ∀ i j, M i j ≤ 1) :
    RoseRoots.rosePerronRoot (Fintype.card ι) hn ≤ perronRoot M hM := by
  classical
  set n := Fintype.card ι with hn_def
  set μ := RoseRoots.rosePerronRoot n hn
  obtain ⟨hμ1, hμeq⟩ := RoseRoots.rose_matrix_perron_root n hn
  have hμn : μ ^ n = μ + 1 := by linarith
  have hA := (isIrreducible_nat_iff M).mp hM
  obtain ⟨b, hb2, hb1⟩ := exists_row_two M hA hsum
  -- the distance `d i` from `i` to `b`
  have hreach : ∀ i, ∃ k, k < n ∧ 0 < (M ^ k) i b := fun i => by
    obtain ⟨k, hk, hpos⟩ := reach_within M hA i b
    exact ⟨k, hk, hpos⟩
  let d : ι → ℕ := fun i => Nat.find (hreach i)
  have hd_lt : ∀ i, d i < n := fun i => (Nat.find_spec (hreach i)).1
  have hd_pos : ∀ i, 0 < (M ^ d i) i b := fun i => (Nat.find_spec (hreach i)).2
  have hd_min : ∀ i k, k < n → 0 < (M ^ k) i b → d i ≤ k :=
    fun i k hk hpos => Nat.find_min' (hreach i) ⟨hk, hpos⟩
  have hd_ne : ∀ i, i ≠ b → 1 ≤ d i := by
    intro i hi
    by_contra h0
    have h0' : d i = 0 := by omega
    have := hd_pos i
    rw [h0', pow_zero, Matrix.one_apply_ne hi] at this
    exact lt_irrefl 0 this
  -- successor of a vertex `i ≠ b`
  have hsucc : ∀ i, i ≠ b → ∃ s, M i s = 1 ∧ (∀ j, j ≠ s → M i j = 0) ∧ d s + 1 = d i := by
    intro i hi
    obtain ⟨s, hs, hz⟩ := exists_succ_of_outDeg_one M (hb1 i hi)
    refine ⟨s, hs, hz, ?_⟩
    obtain ⟨t, ht⟩ : ∃ t, d i = t + 1 := ⟨d i - 1, by have := hd_ne i hi; omega⟩
    have h1 : d s ≤ t := by
      have hp := hd_pos i
      rw [ht, pow_succ_apply_of_succ M hs hz] at hp
      exact hd_min s t (by have := hd_lt i; omega) hp
    have h2 : d i ≤ d s + 1 := by
      have hp := hd_pos s
      rw [← pow_succ_apply_of_succ M hs hz] at hp
      exact hd_min i _ (by have := hd_lt i; omega) hp
    omega
  -- the two successors of `b`
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_two_of_outDeg_two M hb2 (hle b)
  -- not both at distance `n - 1`
  have hnot : ¬ (d p = n - 1 ∧ d q = n - 1) := by
    rintro ⟨hdp, hdq⟩
    have hall : ∀ t, t ≤ n - 1 → ∃ i, d i = t := by
      intro t ht
      induction h : n - 1 - t generalizing t with
      | zero => exact ⟨p, by omega⟩
      | succ k ih =>
        obtain ⟨i, hi⟩ := ih (t + 1) (by omega) (by omega)
        have hib : i ≠ b := by
          intro hib
          have hdb : d b = 0 := by
            have := hd_min b 0 (by omega) (by rw [pow_zero, Matrix.one_apply_eq]; exact one_pos)
            omega
          rw [hib, hdb] at hi
          omega
        obtain ⟨s, -, -, hs⟩ := hsucc i hib
        exact ⟨s, by omega⟩
    let D : ι → Fin n := fun i => ⟨d i, hd_lt i⟩
    have hsurj : Function.Surjective D := by
      intro t
      obtain ⟨i, hi⟩ := hall t.val (by omega)
      exact ⟨i, Fin.ext hi⟩
    have hbij := (Fintype.bijective_iff_surjective_and_card D).mpr ⟨hsurj, by simp [n]⟩
    exact hpq (hbij.1 (Fin.ext (by simp [D, hdp, hdq])))
  -- the subinvariant vector
  let x : ι → ℝ := fun i => μ ^ (n - 1 - d i)
  have hx : ∀ i, 0 ≤ x i := fun i => by positivity
  have hx1 : ∀ i, 1 ≤ x i := fun i => one_le_pow₀ hμ1.le
  refine le_perronRoot_of_le_mulVec M hM x μ hx b (by positivity) fun i => ?_
  have hmul : ((M.map (Nat.cast : ℕ → ℝ)) *ᵥ x) i = ∑ j, (M i j : ℝ) * x j := rfl
  rw [hmul]
  by_cases hib : i = b
  · subst hib
    -- `μ x b = μⁿ = μ + 1 ≤ x p + x q`
    have hxb : μ * x i = μ + 1 := by
      have hd0 : d i = 0 := by
        have := hd_min i 0 (by omega) (by rw [pow_zero, Matrix.one_apply_eq]; exact one_pos)
        omega
      simp only [x, hd0, Nat.sub_zero]
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hμn]
    have hpair : (M i p : ℝ) * x p + (M i q : ℝ) * x q ≤ ∑ j, (M i j : ℝ) * x j := by
      rw [← Finset.sum_pair (f := fun j => (M i j : ℝ) * x j) hpq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (hx j)
    rw [hp, hq, Nat.cast_one, one_mul, one_mul] at hpair
    have hμle : ∀ j, d j ≤ n - 2 → μ ≤ x j := by
      intro j hj
      have : μ ^ 1 ≤ μ ^ (n - 1 - d j) := pow_le_pow_right₀ hμ1.le (by omega)
      simpa [x] using this
    rw [hxb]
    rcases Nat.lt_or_ge (d p) (n - 1) with h | h
    · linarith [hμle p (by omega), hx1 q]
    · have hq' : d q ≤ n - 2 := by
        by_contra hc
        exact hnot ⟨by have := hd_lt p; omega, by have := hd_lt q; omega⟩
      linarith [hμle q hq', hx1 p]
  · obtain ⟨s, hs, hz, hds⟩ := hsucc i hib
    have hsum1 : ∑ j, (M i j : ℝ) * x j = x s := by
      rw [Finset.sum_eq_single s]
      · rw [hs, Nat.cast_one, one_mul]
      · intro j _ hj
        rw [hz j hj, Nat.cast_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ s) h
    rw [hsum1]
    have hle' : d i ≤ n - 1 := by have := hd_lt i; omega
    have : n - 1 - d s = (n - 1 - d i) + 1 := by omega
    simp only [x, this, pow_succ]
    rw [mul_comm]

end Matrix

/-! ## Graph maps on loopless graphs -/

section Graphs

/-- `G` has no loops: no edge starts and ends at the same vertex. -/
def IsLoopless (G : Graph) : Prop := ∀ e : G.E, G.src e ≠ G.tgt e

variable {G : Graph}

/-- On a loopless graph, a reduced edge path of length `≤ 2` crosses each edge at most once. -/
lemma countP_le_one (hG : IsLoopless G) {u w : G.V} {l : List G.Letter} (hp : G.IsPath u w l)
    (hr : FreeGroup.IsReduced l) (hl : l.length ≤ 2) (j : G.E) :
    l.countP (fun a => a.1 = j) ≤ 1 := by
  rcases l with _ | ⟨⟨e, β⟩, _ | ⟨⟨e', β'⟩, _ | ⟨x, l⟩⟩⟩
  · simp
  · rw [List.countP_singleton]
    split <;> omega
  · have hchain : e = e' → β = β' := by
      have h := hr
      unfold FreeGroup.IsReduced at h
      exact List.isChain_pair.mp h
    have hstep : G.start (e', β') = G.finish (e, β) := by
      simp only [Graph.isPath_cons] at hp
      exact hp.2.1
    by_cases he : e = j
    · by_cases he' : e' = j
      · exfalso
        have h1 : e' = e := he'.trans he.symm
        have hβ : β = β' := hchain h1.symm
        rw [h1, ← hβ] at hstep
        cases β
        · exact hG e (by simpa [Graph.start, Graph.finish] using hstep.symm)
        · exact hG e (by simpa [Graph.start, Graph.finish] using hstep)
      · simp [he, he']
    · simp only [List.countP_cons, List.countP_nil, he, decide_false]
      split <;> simp
  · simp at hl

/-- A graph map with entry sum `#E + 1` on a loopless graph has a transition matrix with all
entries `≤ 1`. -/
lemma transitionMatrix_le_one [Nonempty G.E] (hG : IsLoopless G) (f : GraphMap G)
    (hsum : matrixEntrySum f.transitionMatrix = Fintype.card G.E + 1) (i j : G.E) :
    f.transitionMatrix i j ≤ 1 := by
  have hlen : ∑ e, (f.emap e).length = Fintype.card G.E + 1 := by
    rw [← hsum]
    exact (Finset.sum_congr rfl fun e _ => (GraphMap.outDeg_transitionMatrix f e).symm)
  have hpos : ∀ e, 1 ≤ (f.emap e).length := fun e => List.length_pos_iff.mpr (f.ne_nil e)
  have hle2 : (f.emap i).length ≤ 2 := by
    have hδ : ∑ e, ((f.emap e).length - 1) = 1 := by
      have haux : ∑ e, ((f.emap e).length - 1) + Fintype.card G.E = Fintype.card G.E + 1 := by
        calc ∑ e, ((f.emap e).length - 1) + Fintype.card G.E
            = ∑ e, (((f.emap e).length - 1) + 1) := by rw [Finset.sum_add_distrib]; simp
          _ = ∑ e, (f.emap e).length :=
              Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hpos e)
          _ = Fintype.card G.E + 1 := hlen
      omega
    have := Finset.single_le_sum (f := fun e => (f.emap e).length - 1)
      (fun e _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  exact countP_le_one hG (f.isPath i) (f.isReduced i) hle2 j

/-- **The rose bound on loopless graphs.** On a loopless graph with `n ≥ 3` edges, every
irreducible expanding train track map stretches by at least `μ_n`, the minimal stretch factor on
the `n`-rose. (Only irreducibility, expansion and reducedness of edge images are used.) -/
theorem loopless_rose_le_stretchFactor [Nonempty G.E] (hG : IsLoopless G)
    (hn : 3 ≤ Fintype.card G.E) (g : GraphMap G) (hg : g.IsIrreducibleTrainTrack) :
    RoseRoots.rosePerronRoot (Fintype.card G.E) hn ≤ g.stretchFactor hg := by
  have hlow := card_succ_le_entrySum g.transitionMatrix hg.irreducible hg.expanding
  rcases Nat.lt_or_ge (matrixEntrySum g.transitionMatrix) (Fintype.card G.E + 2) with h | h
  · have hsum : matrixEntrySum g.transitionMatrix = Fintype.card G.E + 1 := by omega
    exact rose_le_perronRoot_of_entrySum_succ hn _ hg.irreducible hsum
      (transitionMatrix_le_one hG g hsum)
  · exact rose_le_perronRoot_of_large hn _ hg.irreducible h

/-- **A Midas criterion for loopless graphs.** If a loopless graph with `n ≥ 3` edges carries an
irreducible expanding train track map with entry sum `n + 1` (the smallest possible) and stretch
factor `μ_n`, then the Midas Conjecture holds for it. -/
theorem midas_of_loopless [Nonempty G.E] (hG : IsLoopless G) (hn : 3 ≤ Fintype.card G.E)
    (f : GraphMap G) (hf : f.IsIrreducibleTrainTrack)
    (hsum : matrixEntrySum f.transitionMatrix = Fintype.card G.E + 1)
    (hstretch : f.stretchFactor hf = RoseRoots.rosePerronRoot (Fintype.card G.E) hn) :
    MidasConjecture G := by
  intro _
  refine ⟨f, hf, fun g hg => ?_, fun g hg => ?_⟩
  · rw [hsum]
    exact card_succ_le_entrySum g.transitionMatrix hg.irreducible hg.expanding
  · rw [hstretch]
    exact loopless_rose_le_stretchFactor hG hn g hg

end Graphs

end Loopless

end TrainTrack
