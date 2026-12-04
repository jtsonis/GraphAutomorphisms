import TrainTrack

/-!
# The Midas Conjecture

**Midas Conjecture.** Among irreducible expanding train track maps on a graph `G`, the smallest
stretch factor is attained by a map whose transition matrix has the smallest possible entry sum.

Only train track maps count. The matrix-level form of the conjecture quantifies over train track
transition matrices (`IsTrainTrackTransition`): transition matrices of irreducible expanding train
track maps of `G`. A matrix that is not the transition matrix of such a map plays no role. Since the
stretch factor of a map is the Perron root of its transition matrix, the two forms are equivalent
(`midasConjectureMatrix_iff`).

## Main definitions

* `IsTrainTrackTransition G M`: `M` is the transition matrix of an irreducible expanding train
  track map of `G`
* `MidasConjecture G`: the conjecture for train track maps of `G`
* `MidasConjectureMatrix G`: the conjecture for train track transition matrices of `G`

## Main results

* `midasConjectureMatrix_iff`: the two forms are equivalent

The conjecture is proved for the `n`-rose (`TrainTrack.midas_rose`, `TrainTrack.midasMatrix_rose`
in `RoseTheorem.lean`) and for the `n`-onion (`TrainTrack.midas_onion`,
`TrainTrack.midasMatrix_onion` in `OnionTheorem.lean`), for `n ≥ 3`.
-/

namespace TrainTrack

/-- `M` is a train track transition matrix on `G`: the transition matrix of an irreducible expanding
train track map of `G`. -/
def IsTrainTrackTransition (G : Graph) [Nonempty G.E] (M : Matrix G.E G.E ℕ) : Prop :=
  ∃ f : GraphMap G, f.IsIrreducibleTrainTrack ∧ f.transitionMatrix = M

namespace IsTrainTrackTransition

variable {G : Graph} [Nonempty G.E] {M : Matrix G.E G.E ℕ}

theorem irreducible (hM : IsTrainTrackTransition G M) :
    (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  obtain ⟨f, hf, rfl⟩ := hM
  exact hf.irreducible

theorem expanding (hM : IsTrainTrackTransition G M) : 1 < perronRoot M hM.irreducible := by
  obtain ⟨f, hf, rfl⟩ := hM
  exact hf.expanding

end IsTrainTrackTransition

/-- The transition matrix of an irreducible expanding train track map is a train track transition
matrix; its Perron root is the stretch factor of the map. -/
theorem GraphMap.isTrainTrackTransition {G : Graph} [Nonempty G.E] (f : GraphMap G)
    (hf : f.IsIrreducibleTrainTrack) : IsTrainTrackTransition G f.transitionMatrix :=
  ⟨f, hf, rfl⟩

/-- **Midas Conjecture** for the graph `G`: if `G` carries any irreducible expanding train track
map, then some such map has both the smallest stretch factor and the smallest entry sum. -/
def MidasConjecture (G : Graph) [Nonempty G.E] : Prop :=
  (∃ f : GraphMap G, f.IsIrreducibleTrainTrack) →
    ∃ (f : GraphMap G) (hf : f.IsIrreducibleTrainTrack),
      (∀ g : GraphMap G, g.IsIrreducibleTrainTrack →
        matrixEntrySum f.transitionMatrix ≤ matrixEntrySum g.transitionMatrix) ∧
      ∀ (g : GraphMap G) (hg : g.IsIrreducibleTrainTrack), f.stretchFactor hf ≤ g.stretchFactor hg

/-- Matrix-level Midas Conjecture: the same statement over train track transition matrices. -/
def MidasConjectureMatrix (G : Graph) [Nonempty G.E] : Prop :=
  (∃ M, IsTrainTrackTransition G M) →
    ∃ (M : Matrix G.E G.E ℕ) (hM : IsTrainTrackTransition G M),
      (∀ M', IsTrainTrackTransition G M' → matrixEntrySum M ≤ matrixEntrySum M') ∧
      ∀ (M' : Matrix G.E G.E ℕ) (hM' : IsTrainTrackTransition G M'),
        perronRoot M hM.irreducible ≤ perronRoot M' hM'.irreducible

variable {G : Graph} [Nonempty G.E]

theorem midasConjectureMatrix_of_midasConjecture (h : MidasConjecture G) :
    MidasConjectureMatrix G := by
  rintro ⟨M₀, f₀, hf₀, -⟩
  obtain ⟨f, hf, hsum, hstretch⟩ := h ⟨f₀, hf₀⟩
  refine ⟨f.transitionMatrix, f.isTrainTrackTransition hf, ?_, ?_⟩
  · rintro M' ⟨g, hg, rfl⟩
    exact hsum g hg
  · rintro M' ⟨g, hg, rfl⟩
    exact hstretch g hg

theorem midasConjecture_of_midasConjectureMatrix (h : MidasConjectureMatrix G) :
    MidasConjecture G := by
  rintro ⟨f₀, hf₀⟩
  obtain ⟨M, ⟨f, hf, rfl⟩, hsum, hroot⟩ := h ⟨_, f₀.isTrainTrackTransition hf₀⟩
  exact ⟨f, hf, fun g hg => hsum _ (g.isTrainTrackTransition hg),
    fun g hg => hroot _ (g.isTrainTrackTransition hg)⟩

/-- The two forms of the Midas Conjecture are equivalent. -/
theorem midasConjectureMatrix_iff : MidasConjectureMatrix G ↔ MidasConjecture G :=
  ⟨midasConjecture_of_midasConjectureMatrix, midasConjectureMatrix_of_midasConjecture⟩

end TrainTrack
