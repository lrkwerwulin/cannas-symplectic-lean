import CannasHarness.CodexAIGCChapter27ManifoldSignedChart
import CannasHarness.CodexAIGCChapter27SignedFlattenedChart
import CannasHarness.CodexAIGCChapter27FlattenedLocalHeightModel

set_option autoImplicit false
open Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27ManifoldCriticalModel
open Ch27ManifoldSignedChart Ch27SignedFlattenedChart Ch27SignedChartTransfer
open Ch27CriticalHeight Ch27FlattenedLocalHeightModel

variable {M X E V P N : Type*} [TopologicalSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Critical-slice and Hessian data in a true coordinate chart imply the
intrinsic local height model on its original domain. -/
theorem localHeightModelAt_of_coordinate_flattening
    (h : M → ℝ) (c : OpenPartialHomeomorph M X) {p : M} (hp : p ∈ c.source)
    (k : OpenPartialHomeomorph X (E × V)) (hx : c p ∈ k.source) {u : E} (hu : k (c p) = (u,0))
    (hf : ContDiffAt ℝ 3 (h ∘ c.symm) (c p)) (hk : DifferentiableAt ℝ k (c p))
    (hi : ContDiffAt ℝ 3 k.symm (u,0))
    (hc : ∀ᶠ b in 𝓝 u, fderiv ℝ (h ∘ c.symm) (k.symm (b,0)) = 0)
    (hdim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (fderiv ℝ (h ∘ c.symm)) (c p)).toLinearMap)
       = Module.finrank ℝ E)
    (W : Submodule ℝ X)
    (hW : IsCompl W (LinearMap.ker (fderiv ℝ (fderiv ℝ (h ∘ c.symm)) (c p)).toLinearMap))
    (S : W ≃L[ℝ] (P × N))
    (hsign : ∀ w : W, (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (h ∘ c.symm)) (c p) w w = signedHeight (S w))
    (hP : Subsingleton P ∨ 1 < Module.rank ℝ P)
    (hN : Subsingleton N ∨ 1 < Module.rank ℝ N) :
    LocalHeightModelAt h p := by
  obtain ⟨a,ha,_,hay,_,hh⟩ :=
    exists_signed_normal_form_of_flattening (h ∘ c.symm) k hx hu hf hk hi hc hdim W hW S hsign
  obtain ⟨b,hb,_,hby,_,hheight⟩ :=
    exists_height_chart_of_coordinate_height h c hp a ha hay (fun y ↦ signedHeight y.2) hh
  exact localHeightModelAt_of_signed_height h p u b hb hby hheight hP hN

end CannasHarness.Smooth.Ch27ManifoldCriticalModel
