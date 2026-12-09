import CannasHarness.CodexAIGCUnnumbered24BundleSections

/-! # §25.4: equivariant diffeomorphisms descend to the principal-bundle base -/
set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Function

namespace CannasHarness.Smooth.Ch25Descent

variable {D G E P F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
  [TopologicalSpace B] [ChartedSpace F B]
  {ψ : SmoothAction D G E P} {π : P → B}

private theorem projection_surjective (h : IsPrincipalBundle (F := F) ψ π) : Surjective π := by
  intro b
  obtain ⟨U, s, _, hb, _, hs⟩ := h.exists_localSmoothSection b
  exact ⟨s b, hs b hb⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ P] in
private theorem projection_invariant (h : IsPrincipalBundle (F := F) ψ π) (g : G) (x : P) :
    π (ψ.action g x) = π x := by
  have hmem : ψ.action g x ∈ ψ.orbit x := ⟨g, rfl⟩
  rwa [← h.fibers x] at hmem

private def descend (h : IsPrincipalBundle (F := F) ψ π) (f : P → P) (b : B) : B :=
  π (f ((projection_surjective h b).choose))

private theorem descend_computes (h : IsPrincipalBundle (F := F) ψ π) {f : P → P}
    (hf : ∀ g x, f (ψ.action g x) = ψ.action g (f x)) (x : P) :
    descend h f (π x) = π (f x) := by
  let y := (projection_surjective h (π x)).choose
  have hy : π y = π x := (projection_surjective h (π x)).choose_spec
  have hm : y ∈ ψ.orbit x := by
    rw [← h.fibers x]
    exact hy
  obtain ⟨g, hg⟩ := hm
  change π (f y) = π (f x)
  rw [← hg, hf, projection_invariant h]

private theorem descend_smooth (h : IsPrincipalBundle (F := F) ψ π) {f : P → P}
    (hf : ∀ g x, f (ψ.action g x) = ψ.action g (f x))
    (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (descend h f) := by
  intro b
  obtain ⟨U, s, hU, hb, hsm, hπs⟩ := h.exists_localSmoothSection b
  have hloc : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (π ∘ f ∘ s) U :=
    (h.projection_smooth.comp hs).comp_contMDiffOn hsm
  have heq : EqOn (π ∘ f ∘ s) (descend h f) U := by
    intro y hy
    change π (f (s y)) = descend h f y
    exact ((congrArg (descend h f) (hπs y hy)).symm.trans
      (descend_computes h hf (s y))).symm
  exact (hloc.congr (fun y hy => (heq hy).symm)).contMDiffAt (hU.mem_nhds hb)

/-- The actual smooth descent of a diffeomorphism commuting with the principal group action. -/
def descendedDiffeomorph (h : IsPrincipalBundle (F := F) ψ π)
    (f : P ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ P)
    (hf : ∀ g x, f (ψ.action g x) = ψ.action g (f x)) :
    B ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ B := by
  have hfi : ∀ g x, f.symm (ψ.action g x) = ψ.action g (f.symm x) := by
    intro g x
    apply f.injective
    change f (f.symm (ψ.action g x)) = f (ψ.action g (f.symm x))
    rw [f.apply_symm_apply, hf, f.apply_symm_apply]
  refine ⟨⟨descend h f, descend h f.symm, ?_, ?_⟩,
    descend_smooth h hf f.contMDiff, descend_smooth h hfi f.symm.contMDiff⟩
  · intro b
    obtain ⟨x,rfl⟩ := projection_surjective h b
    rw [descend_computes h hf, descend_computes h hfi, f.symm_apply_apply]
  · intro b
    obtain ⟨x,rfl⟩ := projection_surjective h b
    rw [descend_computes h hfi, descend_computes h hf, f.apply_symm_apply]

/-- The descended diffeomorphism is the unique smooth diffeomorphism commuting with projection. -/
theorem existsUnique_descendedDiffeomorph (h : IsPrincipalBundle (F := F) ψ π)
    (f : P ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ P)
    (hf : ∀ g x, f (ψ.action g x) = ψ.action g (f x)) :
    ∃! bmap : B ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ B, ∀ x, bmap (π x) = π (f x) := by
  refine ⟨descendedDiffeomorph h f hf, descend_computes h hf, ?_⟩
  intro bmap hb
  ext b
  obtain ⟨x,rfl⟩ := projection_surjective h b
  exact (hb x).trans (descend_computes h hf x).symm

#print axioms descendedDiffeomorph
#print axioms existsUnique_descendedDiffeomorph
end CannasHarness.Smooth.Ch25Descent
