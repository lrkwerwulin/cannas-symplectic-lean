import CannasHarness.HW23ActualFixedPointMixedJet
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Transport the real metric normalization of the genuine original
radian generator through an ordinary chart. This is an exact local
pullback identity, not a Haar construction or a boundary integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Function ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual intrinsic orbit field at radian time zero. -/
def actualNativeRadianField (q : M) : E :=
  (show ℝ →L[ℝ] E from mfderiv IR IE (fun t : ℝ => (t : RadianCircle) +ᵥ q) 0) 1

variable (p : M)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

/-- The literal inverse-chart differential, as a map between the model
and the actual tangent fiber at the chart inverse point. -/
def ordinaryChartInverseD (y : E) : E →L[ℝ] E :=
  mfderiv IE IE (c).symm y

variable (hA : ActualRadianActionSmooth (E := E) (M := M))

include hA in
/-- The genuine chart field on its target pulls back to the intrinsic
manifold generator with no extra factor of 2π. -/
theorem ordinaryChartInverseD_map_radianField
    (y : E) (hy : y ∈ (c).target) :
    ordinaryChartInverseD p y (actualRadianChartField p y) =
      actualNativeRadianField (E := E) ((c).symm y) := by
  let q : M := (c).symm y
  let orbit : ℝ → M := fun t => (t : RadianCircle) +ᵥ q
  have h0 : orbit 0 = q := zero_vadd RadianCircle q
  have hArg : ContMDiff IR ((IR).prod IE) ∞
      (fun t : ℝ => ((t : RadianCircle),q)) :=
    actualRadianCircle_coe_smooth.prodMk contMDiff_const
  have hOrbit : ContMDiff IR IE ∞ orbit :=
    (show ContMDiff ((IR).prod IE) IE ∞ (fun gq : RadianCircle × M => gq.1 +ᵥ gq.2) from hA).comp hArg
  have hQ : q ∈ (c).source := (c).map_target hy
  have hQchart : q ∈ (chartAt E p).source := by rwa [← extChartAt_source (I := IE)]
  have hRead : MDifferentiableAt IE IE c q :=
    mdifferentiableAt_extChartAt hQchart
  have hOrbitD : MDifferentiableAt IR IE orbit 0 :=
    hOrbit.contMDiffAt.mdifferentiableAt (by simp)
  have hChain : (show ℝ →L[ℝ] E from mfderiv IR IE (c ∘ orbit) 0) =
      (show E →L[ℝ] E from mfderiv IE IE c (orbit 0)).comp
        (show ℝ →L[ℝ] E from mfderiv IR IE orbit 0) :=
    mfderiv_comp_of_eq (y := q) hRead hOrbitD h0
  have hReadEq : (show E →L[ℝ] E from mfderiv IE IE c (orbit 0)) =
      (show E →L[ℝ] E from mfderiv IE IE c q) := by
    exact congrArg (fun z : M => (show E →L[ℝ] E from mfderiv IE IE c z)) h0
  rw [hReadEq] at hChain
  have hField : actualRadianChartField p y =
      (mfderiv IE IE c q) (actualNativeRadianField (E := E) q) := by
    have hh := congrArg (fun L : ℝ →L[ℝ] E => L 1) hChain
    rw [mfderiv_eq_fderiv,fderiv_apply_one_eq_deriv,ContinuousLinearMap.comp_apply] at hh
    exact hh
  have hInv : (ordinaryChartInverseD p y).comp
      (show E →L[ℝ] E from mfderiv IE IE c q) = ContinuousLinearMap.id ℝ E := by
    have hRaw := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := IE) hy
    rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at hRaw
    change (ordinaryChartInverseD p y).comp
      (show E →L[ℝ] E from mfderiv IE IE c q) = ContinuousLinearMap.id ℝ E at hRaw
    exact hRaw
  rw [hField]
  exact congrArg (fun L : E →L[ℝ] E => L (actualNativeRadianField (E := E) q)) hInv

/-- Pull back the original tangent metric coefficients by the two
actual inverse-chart differentials. -/
def ordinaryChartMetric (G : M → E →L[ℝ] E →L[ℝ] ℝ) (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ E E ℝ).flip (ordinaryChartInverseD p y)).comp
    (G ((c).symm y))).comp (ordinaryChartInverseD p y)

omit [IsManifold IE ∞ M] [AddAction RadianCircle M] in
theorem ordinaryChartMetric_apply (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (y u v : E) :
    ordinaryChartMetric p G y u v =
      G ((c).symm y) (ordinaryChartInverseD p y u) (ordinaryChartInverseD p y v) :=
  rfl

omit [AddAction RadianCircle M] in
/-- No frame or metric is changed at the critical point by the native
center chart, because its tangent coordinate change is the identity. -/
theorem ordinaryChartMetric_atCenter
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    ordinaryChartMetric p G z₀ u v = G p u v := by
  have hD : ordinaryChartInverseD p z₀ = ContinuousLinearMap.id ℝ E := by
    have hRaw := mfderivWithin_range_extChartAt_symm (I := IE) (x := p)
    rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at hRaw
    change ordinaryChartInverseD p z₀ = ContinuousLinearMap.id ℝ E at hRaw
    exact hRaw
  rw [ordinaryChartMetric_apply,(c).left_inv (mem_extChartAt_source p),hD]
  rfl

/-- The normalization evaluated on an arbitrary actual manifold tangent
vector, using the supplied metric and the intrinsic generator. -/
def actualNativeNormalizedCovector
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (q : M) : E →L[ℝ] ℝ :=
  let X := actualNativeRadianField (E := E) q
  (G q X X)⁻¹ • G q X

omit [IsManifold IE ∞ M] in
theorem actualNativeNormalizedCovector_apply
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (q : M) (v : E) :
    let X := actualNativeRadianField (E := E) q
    actualNativeNormalizedCovector G q v = G q X v / G q X X := by
  simp only [actualNativeNormalizedCovector,smul_apply,smul_eq_mul,div_eq_mul_inv]
  rw [mul_comm]

include hA in
/-- Literal pullback by the ordinary inverse chart: the normalized
metric ratio for the real coordinate field equals the value of the
intrinsic normalization on the actual pulled-back tangent vector.
On the nonfixed open locus this is the original θ formula. -/
theorem actualNativeNormalizedCovector_pullback
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (y : E) (hy : y ∈ (c).target) (v : E) :
    actualNativeNormalizedCovector G ((c).symm y) (ordinaryChartInverseD p y v) =
      ordinaryChartMetric p G y (actualRadianChartField p y) v /
        ordinaryChartMetric p G y (actualRadianChartField p y) (actualRadianChartField p y) := by
  simp only [actualNativeNormalizedCovector_apply,ordinaryChartMetric_apply,
    ordinaryChartInverseD_map_radianField p hA y hy]

omit [IsManifold IE ∞ M] in
/-- The literal frame norm is preserved if the actual fixed tangent
action preserves the chosen metric and the frame reads its diagonal. -/
theorem actualNorm_fromMetric
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (diag : ∀ v : E, G p v v = ‖v‖ ^ 2)
    (invAt : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent IE p g v) (actualFixedTangent IE p g v) = G p v v) :
    ∀ (g : RadianCircle) (v : E), ‖actualFixedTangent IE p g v‖ = ‖v‖ := by
  intro g v
  have hi := invAt g v
  rw [diag,diag] at hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi

#print axioms ordinaryChartInverseD_map_radianField
#print axioms ordinaryChartMetric_apply
#print axioms ordinaryChartMetric_atCenter
#print axioms actualNativeNormalizedCovector_pullback
#print axioms actualNorm_fromMetric
end CannasHarness.Smooth.HW23ActualChartMetricContraction
