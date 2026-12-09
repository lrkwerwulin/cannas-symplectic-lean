import CannasHarness.CodexAIGCChapter27SignedFlattenedChart
import CannasHarness.CodexAIGCChapter27FlattenedLocalHeightModel

set_option autoImplicit false
open Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27FlatteningToLocalModel
open Ch27SignedFlattenedChart Ch27SignedChartTransfer Ch27CriticalHeight Ch27FlattenedLocalHeightModel

variable {X E V P N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The real critical-slice normal form yields the local height-model input to
the connected-fiber proof. Hypotheses concern actual smooth charts, Hessians,
and ranks; a local height model is not assumed. -/
theorem localHeightModelAt_of_flattening
    (f : X → ℝ) (k : OpenPartialHomeomorph X (E × V))
    {x : X} (hx : x ∈ k.source) {u : E} (hu : k x = (u,0))
    (hf : ContDiffAt ℝ 3 f x) (hk : DifferentiableAt ℝ k x)
    (hi : ContDiffAt ℝ 3 k.symm (u,0))
    (hc : ∀ᶠ b in 𝓝 u, fderiv ℝ f (k.symm (b,0)) = 0)
    (hdim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (fderiv ℝ f) x).toLinearMap)
       = Module.finrank ℝ E)
    (W : Submodule ℝ X)
    (hW : IsCompl W (LinearMap.ker (fderiv ℝ (fderiv ℝ f) x).toLinearMap))
    (S : W ≃L[ℝ] (P × N))
    (hsign : ∀ w : W, (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ f) x w w = signedHeight (S w))
    (hP : Subsingleton P ∨ 1 < Module.rank ℝ P)
    (hN : Subsingleton N ∨ 1 < Module.rank ℝ N) :
    LocalHeightModelAt f x := by
  obtain ⟨a,ha,_,haz,_,h⟩ :=
    exists_signed_normal_form_of_flattening f k hx hu hf hk hi hc hdim W hW S hsign
  exact localHeightModelAt_of_signed_height f x u a ha haz h hP hN

end CannasHarness.Smooth.Ch27FlatteningToLocalModel
