import CannasHarness.Chapter30MarkedActualPencilIntegralEquation

/-! The finite endpoint mesh integral commutes with addition and actual
continuous linear maps. Both identities follow from its same signed
mesh sums on the literal compact clock, not from a second integration. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter Function CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped Topology BigOperators

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem marked_endpoint_integral_add_integrands
    {K : Set ℝ} (hK : IsCompact K) (hConv : Convex ℝ K) {f g : ℝ → X}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) {a b : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) :
    markedEndpointIntegral (fun t => f t+g t) a b =
      markedEndpointIntegral f a b+markedEndpointIntegral g a b := by
  apply tendsto_nhds_unique (marked_endpoint_sum_tendsto hK hConv (hf.add hg) ha hb)
  have h := (marked_endpoint_sum_tendsto hK hConv hf ha hb).add
    (marked_endpoint_sum_tendsto hK hConv hg ha hb)
  apply h.congr'
  exact Eventually.of_forall fun n => by
    simp only [markedEndpointSum,meshAverage,Function.comp_apply,Pi.add_apply,Finset.sum_add_distrib,smul_add]

theorem marked_endpoint_integral_map_clm
    (L : X →L[ℝ] Y) {K : Set ℝ} (hK : IsCompact K) (hConv : Convex ℝ K) {f : ℝ → X}
    (hf : ContinuousOn f K) {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) :
    markedEndpointIntegral (fun t => L (f t)) a b = L (markedEndpointIntegral f a b) := by
  apply tendsto_nhds_unique
    (marked_endpoint_sum_tendsto hK hConv (L.continuous.comp_continuousOn hf) ha hb)
  have h := (L.continuous.tendsto (markedEndpointIntegral f a b)).comp
    (marked_endpoint_sum_tendsto hK hConv hf ha hb)
  apply h.congr'
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply,markedEndpointSum,meshAverage,map_smul,map_sum]

omit [CompleteSpace X] in
theorem marked_endpoint_integral_eval_clm
    {K : Set ℝ} (hK : IsCompact K) (hConv : Convex ℝ K) {f : ℝ → X →L[ℝ] Y}
    (hf : ContinuousOn f K) {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (u : X) :
    (markedEndpointIntegral f a b) u = markedEndpointIntegral (fun t => f t u) a b :=
  (marked_endpoint_integral_map_clm (ContinuousLinearMap.apply ℝ Y u) hK hConv hf ha hb).symm

end Cannas.ActualCoisotropicAffine
