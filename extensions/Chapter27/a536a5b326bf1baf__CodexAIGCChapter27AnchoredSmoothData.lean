import CannasHarness.CodexAIGCChapter27AnchoredFrechetChart
import CannasHarness.CodexAIGCChapter27CoordinateNormalHessianControl
import CannasHarness.CodexAIGCChapter27RayData

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27AnchoredSmoothData
open Ch27CoordinateNormalDerivatives Ch27CoordinateNormalHessian Ch27CoordinateNormalHessianControl
open Ch27AnchoredFrechetChart Ch27RayData
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def CriticalZeroSlice (f : E × V → ℝ) (u : E) : Prop :=
  ∀ᶠ b in 𝓝 u, fderiv ℝ f (b,0) = 0

theorem exists_normalTaylorInputs_of_C3
    (f : E × V → ℝ) (u : E) {S : Set (E × V)} (hS : S ∈ 𝓝 (u,0))
    (hf : ContDiffAt ℝ 3 f (u,0)) (hc : CriticalZeroSlice f u) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ Metric.ball (u,0) r ⊆ S ∧
      NormalTaylorInputs f (normalDifferential f) (normalHessian f) u r L := by
  have hfp : Tendsto (Prod.fst : E × V → E) (𝓝 (u,(0 : V))) (𝓝 u) :=
    continuous_fst.continuousAt
  have hc' : {x : E × V | fderiv ℝ f (x.1,0) = 0} ∈ 𝓝 (u,(0 : V)) :=
    hfp.eventually hc
  obtain ⟨r,L,hr,hL,hfit,hsm,hLip⟩ := exists_ball_normalHessian_control hf (inter_mem hS hc')
  refine ⟨r,L,hr,hL,hfit.trans inter_subset_left, ⟨hLip, coordinate_segment_derivatives f u r hsm, ?_⟩⟩
  intro x hx
  have hv : fderiv ℝ f (x.1,0) = 0 := (hfit hx).2
  simp only [normalDifferential, hv, map_zero]

end CannasHarness.Smooth.Ch27AnchoredSmoothData
