import CannasHarness.CodexAIGCUnnumbered25InvariantWedge
import CannasHarness.CodexAIGCUnnumbered24BundleSections

/-! §25.3, physical p.166 b009: principal pullback is injective;
any descended form necessarily agrees locally with pullback by a smooth
principal section. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch25BasicDescent

variable {D G E P F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace B] [ChartedSpace F B]
  {ψ : SmoothAction D G E P} {π : P → B}

private theorem section_derivative_rightInverse (h : IsPrincipalBundle (F := F) ψ π)
    {U : Set B} {s : B → P} (hU : IsOpen U)
    (hsm : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U)
    (hπs : ∀ y ∈ U, π (s y) = y) {y : B} (hy : y ∈ U) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π (s y) : E →L[ℝ] F).comp
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s y) = ContinuousLinearMap.id ℝ F := by
  have he : (π ∘ s) =ᶠ[𝓝 y] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hπs
  have hs := ((hsm y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  exact (mfderiv_comp y (h.projection_smooth.mdifferentiableAt (by simp)) hs).symm.trans
    ((he.mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,F))).trans mfderiv_id)

/-- Pulling back a projected form by any smooth local section recovers
the original form throughout the domain of the section. -/
theorem principalFormPullback_localSection (h : IsPrincipalBundle (F := F) ψ π)
    {U : Set B} {s : B → P} (hU : IsOpen U)
    (hsm : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U)
    (hπs : ∀ y ∈ U, π (s y) = y)
    {k : ℕ} (β : Form F B k) :
    ∀ y ∈ U, (Form.pullback (E := F) s (Form.pullback (E := E) π β)) y = β y := by
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro v
  let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π (s y)
  let ds : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s y
  let β' (x : B) : F [⋀^Fin k]→L[ℝ] ℝ := β x
  change β' (π (s y)) (fun i => dπ (ds (v i))) = β' y v
  rw [hπs y hy]
  have hD := section_derivative_rightInverse h hU hsm hπs hy
  change dπ.comp ds = ContinuousLinearMap.id ℝ F at hD
  congr 1
  funext i
  exact congrArg (fun L : F →L[ℝ] F => L (show F from v i)) hD

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ P]

/-- Injectivity for the actual principal projection pullback, even on
native form fields without the smoothness predicate. -/
theorem principalFormPullback_injective (h : IsPrincipalBundle (F := F) ψ π) (k : ℕ) :
    Function.Injective (Form.pullback (E := E) π : Form F B k → Form E P k) := by
  intro α β he
  funext y
  obtain ⟨U,s,hU,hy,hs,hπs⟩ := h.exists_localSmoothSection y
  have hα := principalFormPullback_localSection h hU hs hπs α y hy
  have hβ := principalFormPullback_localSection h hU hs hπs β y hy
  rw [he] at hα
  exact hα.symm.trans hβ

/-- The uniqueness direction of the smooth basic-form descent.
Existence is a separate claim. -/
theorem principalTwoForm_uniqueSmoothDescent (h : IsPrincipalBundle (F := F) ψ π)
    (η : Form E P 2) :
    (∃ β : Form F B 2, β.IsSmooth ∧ Form.pullback (E := E) π β = η) ↔
    ∃! β : Form F B 2, β.IsSmooth ∧ Form.pullback (E := E) π β = η := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨β, hβ, ?_⟩
    intro γ hγ
    exact principalFormPullback_injective h 2 (hγ.2.trans hβ.2.symm)
  · exact ExistsUnique.exists

end CannasHarness.Smooth.Ch25BasicDescent

#print axioms CannasHarness.Smooth.Ch25BasicDescent.principalFormPullback_localSection
#print axioms CannasHarness.Smooth.Ch25BasicDescent.principalFormPullback_injective
#print axioms CannasHarness.Smooth.Ch25BasicDescent.principalTwoForm_uniqueSmoothDescent
