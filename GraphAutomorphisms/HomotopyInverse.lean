import OnionTheorem

/-!
# Homotopy equivalences from homotopy inverses

`GraphMap.isHomotopyEquiv_of_inverse` (in `OnionTheorem.lean`) needs an inverse `g` with
`g ∘ f = id` on vertices and `g ∘ f = id`, `f ∘ g = id` on the free group on the edges. That fails
for maps that identify vertices. This file proves the general criterion: `g ∘ f` and `f ∘ g` need
only be homotopic to the identity.

* `GraphMap.isHomotopyEquiv_of_homotopy`: suppose there are paths `h v : v → g(f(v))` with
  `g(f(e)) ≃ (h (src e))⁻¹ · e · h (tgt e)` for every edge `e`, and elements `K w` of the free group
  with `f(g(e)) = (K (src e))⁻¹ · e · K (tgt e)` for every edge `e`. Then `f` is a homotopy
  equivalence.
-/

namespace TrainTrack

namespace GraphMap

variable {G : Graph}

/-- The group element of a letter. -/
lemma mk_singleton (a : G.Letter) :
    FreeGroup.mk [a] = if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹ := by
  rcases a with ⟨e, b⟩
  cases b
  · simp [← FreeGroup.inv_mk, FreeGroup.mk_eq_inv_of]
  · simp [FreeGroup.mk_eq_of]

/-- **Telescoping.** If a group endomorphism `φ` of the free group on the edges sends each edge
`e` to `(H (src e))⁻¹ · e · H (tgt e)`, then it sends each path `l : u → w` to
`(H u)⁻¹ · l · H w`. -/
lemma conj_of_path (φ : FreeGroup G.E →* FreeGroup G.E) (H : G.V → FreeGroup G.E)
    (hφ : ∀ e, φ (FreeGroup.of e) = (H (G.src e))⁻¹ * FreeGroup.of e * H (G.tgt e)) :
    ∀ (l : List G.Letter) (u w : G.V), G.IsPath u w l →
      φ (FreeGroup.mk l) = (H u)⁻¹ * FreeGroup.mk l * H w
  | [], u, w, h => by
    simp only [Graph.isPath_nil] at h
    subst h
    simp [← FreeGroup.one_eq_mk]
  | a :: l, u, w, h => by
    rw [Graph.isPath_cons] at h
    obtain ⟨ha, hl⟩ := h
    rw [Graph.mk_cons_eq, map_mul, conj_of_path φ H hφ l _ w hl, mk_singleton]
    rcases a with ⟨e, b⟩
    cases b
    · simp only [Graph.start] at ha
      simp only [Bool.false_eq_true, ite_false, map_inv, hφ, Graph.finish, ← ha]
      group
    · simp only [Graph.start] at ha
      simp only [ite_true, hφ, Graph.finish, ← ha]
      group

/-- **A graph map with a homotopy inverse is a homotopy equivalence.** -/
theorem isHomotopyEquiv_of_homotopy (f g : GraphMap G) (h : G.V → List G.Letter)
    (hh : ∀ v, G.IsPath v (g.vmap (f.vmap v)) (h v)) (K : G.V → FreeGroup G.E)
    (hgf : ∀ e, g.freeHom (f.freeHom (FreeGroup.of e)) =
      (FreeGroup.mk (h (G.src e)))⁻¹ * FreeGroup.of e * FreeGroup.mk (h (G.tgt e)))
    (hfg : ∀ e, f.freeHom (g.freeHom (FreeGroup.of e)) =
      (K (G.src e))⁻¹ * FreeGroup.of e * K (G.tgt e)) :
    f.IsHomotopyEquiv := by
  have GF := conj_of_path (g.freeHom.comp f.freeHom) (fun v => FreeGroup.mk (h v)) hgf
  have FG := conj_of_path (f.freeHom.comp g.freeHom) K hfg
  simp only [MonoidHom.comp_apply] at GF FG
  have hred : ∀ {l : List G.Letter}, FreeGroup.IsReduced l → FreeGroup.reduce l = l :=
    fun h => h.reduce_eq
  -- two reduced words with the same group element are equal
  have word_eq : ∀ {l₁ l₂ : List G.Letter}, FreeGroup.IsReduced l₁ → FreeGroup.IsReduced l₂ →
      FreeGroup.mk l₁ = FreeGroup.mk l₂ → l₁ = l₂ := by
    intro l₁ l₂ h₁ h₂ h
    have := congrArg FreeGroup.toWord h
    rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hred h₁, hred h₂] at this
  intro u w
  refine ⟨fun l hl => ⟨Graph.isPath_reduce (f.isPath_mapPath hl.1),
    FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem⟩, ?_, ?_⟩
  · -- injective: apply `g`
    intro l₁ h₁ l₂ h₂ hl
    have h0 : FreeGroup.reduce (f.mapPath l₁) = FreeGroup.reduce (f.mapPath l₂) := hl
    have h3 := congrArg FreeGroup.mk h0
    rw [FreeGroup.reduce.self, FreeGroup.reduce.self, mk_mapPath, mk_mapPath] at h3
    have h4 := congrArg g.freeHom h3
    rw [GF l₁ u w h₁.1, GF l₂ u w h₂.1] at h4
    exact word_eq h₁.2 h₂.2 (mul_left_cancel (mul_right_cancel h4))
  · -- surjective
    intro l' hl'
    set l := FreeGroup.reduce (h u ++ g.mapPath l' ++ FreeGroup.invRev (h w)) with hl_def
    have hpath : G.IsPath u w (h u ++ g.mapPath l' ++ FreeGroup.invRev (h w)) :=
      Graph.isPath_append.mpr ⟨_, Graph.isPath_append.mpr ⟨_, hh u, g.isPath_mapPath hl'.1⟩,
        Graph.isPath_invRev (hh w)⟩
    have hlp : G.IsPath u w l := Graph.isPath_reduce hpath
    refine ⟨l, ⟨hlp, FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem⟩, ?_⟩
    have hmk : FreeGroup.mk l =
        FreeGroup.mk (h u) * g.freeHom (FreeGroup.mk l') * (FreeGroup.mk (h w))⁻¹ := by
      rw [hl_def, FreeGroup.reduce.self, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_mapPath,
        FreeGroup.inv_mk]
    -- `g (f l) = g l'`
    have hg : g.freeHom (f.freeHom (FreeGroup.mk l)) = g.freeHom (FreeGroup.mk l') := by
      rw [GF l u w hlp, hmk]
      group
    -- apply `f`: `f l` and `l'` are paths `f u → f w`
    have hf := congrArg f.freeHom hg
    have hfl : G.IsPath (f.vmap u) (f.vmap w) (f.mapPath l) := f.isPath_mapPath hlp
    rw [← mk_mapPath f l, FG (f.mapPath l) _ _ hfl, FG l' _ _ hl'.1] at hf
    have hfin : FreeGroup.mk (f.mapPath l) = FreeGroup.mk l' :=
      mul_left_cancel (mul_right_cancel hf)
    show FreeGroup.reduce (f.mapPath l) = l'
    calc FreeGroup.reduce (f.mapPath l) = (FreeGroup.mk (f.mapPath l)).toWord :=
          FreeGroup.toWord_mk.symm
      _ = (FreeGroup.mk l').toWord := by rw [hfin]
      _ = l' := by rw [FreeGroup.toWord_mk, hred hl'.2]

/-- The edge-level hypothesis of `isHomotopyEquiv_of_homotopy`, checkable on words. -/
lemma freeHom_comp_of_reduce (f g : GraphMap G) (e : G.E) (p q : List G.Letter)
    (h : FreeGroup.reduce (g.mapPath (f.emap e)) =
      FreeGroup.reduce (FreeGroup.invRev p ++ [(e, true)] ++ q)) :
    g.freeHom (f.freeHom (FreeGroup.of e)) = (FreeGroup.mk p)⁻¹ * FreeGroup.of e * FreeGroup.mk q := by
  have h1 : f.freeHom (FreeGroup.of e) = FreeGroup.mk (f.emap e) := by
    simp only [freeHom, FreeGroup.lift_apply_of]
  rw [h1, ← mk_mapPath, ← FreeGroup.reduce.self, h, FreeGroup.reduce.self, ← FreeGroup.mul_mk,
    ← FreeGroup.mul_mk, FreeGroup.inv_mk, FreeGroup.mk_eq_of]

end GraphMap

end TrainTrack
