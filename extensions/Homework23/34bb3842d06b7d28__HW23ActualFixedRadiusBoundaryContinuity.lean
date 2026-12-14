import CannasHarness.HW23ActualBoundaryTaggedLimit
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Fixed-radius continuity of the genuine negative moment times the
normalized connection, evaluated on the original native clockwise
circle velocity. The proof uses the actual chart metric on its target;
one continuity assertion at the central fixed point would not suffice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualFixedRadiusBoundaryContinuity
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (p : M)
local notation "c" => extChartAt IE p

/-- The coordinate generator is smooth at every actual chart target
point. Unlike the existing fixed-point jet, the proof here does not
require the point to be fixed: only the real time 0 identity is used. -/
theorem actualRadianChartField_smoothAt_target
    (hA : ActualRadianActionSmooth (E := E) (M := M)) (y : E) (hy : y ∈ (c).target) :
    ContDiffAt ℝ ∞ (actualRadianChartField p) y := by
  have hx : (c).symm y ∈ (chartAt E p).source := by
    rw [← extChartAt_source (I := IE)]
    exact (c).map_target hy
  have hInv : ContMDiffAt IE IE ∞ (c).symm y := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hy).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hArg : ContMDiffAt ((IR).prod IE) ((IR).prod IE) ∞
      (fun s : ℝ × E => ((s.1 : RadianCircle),(c).symm s.2)) ((0:ℝ),y) :=
    (actualRadianCircle_coe_smooth.contMDiffAt.comp ((0:ℝ),y) contMDiffAt_fst).prodMk
      (hInv.comp ((0:ℝ),y) (contMDiffAt_snd : ContMDiffAt ((IR).prod IE) IE ∞ Prod.snd ((0:ℝ),y)))
  have hAct : ContMDiffAt ((IR).prod IE) IE ∞
      (fun s : ℝ × E => (s.1 : RadianCircle) +ᵥ (c).symm s.2) ((0:ℝ),y) :=
    (show ContMDiff ((IR).prod IE) IE ∞ (fun gq : RadianCircle × M => gq.1 +ᵥ gq.2) from hA).contMDiffAt.comp
      ((0:ℝ),y) hArg
  have hRead : ContMDiffAt IE IE ∞ c (((0:ℝ) : RadianCircle) +ᵥ (c).symm y) := by
    have h0 : (((0:ℝ) : RadianCircle) +ᵥ (c).symm y) = (c).symm y := by simp
    rw [h0]
    exact contMDiffAt_extChartAt' hx
  have hJoint : ContMDiffAt ((IR).prod IE) IE ∞ (actualRadianActionInChart p) ((0 : ℝ),y) :=
    hRead.comp ((0:ℝ),y) hAct
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hJoint
  have hF := hJoint.contDiffAt
  have hFD := hF.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)
  have hArg' : ContDiffAt ℝ ∞ (fun v : E => ((0:ℝ),v)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  have hDeriv : ContDiffAt ℝ ∞ (fun v : E =>
      fderiv ℝ (actualRadianActionInChart p) (0,v)) y := hFD.comp y hArg'
  have hcst : ContDiffAt ℝ ∞ (fun _ : E => ((1 : ℝ),(0 : E))) y := contDiffAt_const
  have hClock : Tendsto (fun v : E => ((0:ℝ),v)) (𝓝 y) (𝓝 ((0:ℝ),y)) :=
    hArg'.continuousAt
  have hF₁ : ContDiffAt ℝ 1 (actualRadianActionInChart p) ((0:ℝ),y) :=
    hF.of_le (by simp)
  have hLoc : ∀ᶠ q in 𝓝 ((0:ℝ),y), DifferentiableAt ℝ (actualRadianActionInChart p) q :=
    (hF₁.eventually (by simp)).mono (fun _ h => h.differentiableAt_one)
  have hEv : actualRadianChartField p =ᶠ[𝓝 y]
      (fun v : E => fderiv ℝ (actualRadianActionInChart p) (0,v) (1,0)) := by
    filter_upwards [hClock.eventually hLoc] with v hv
    exact (HasFDerivAt.comp_hasDerivAt (0:ℝ) hv.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0:ℝ) v).hasDerivAt).deriv
  exact (hDeriv.clm_apply hcst).congr_of_eventuallyEq hEv

/-- On any collection of times for which the true clockwise circle
lies in the chart and avoids the zero field, the native coefficient
is continuous along that original circle. Positive definiteness is
only used to rule out the actual denominator zero. -/
theorem actualClockwisePrimitiveCoeff_continuousOn
    (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (μ : M → ℝ) (hμ : Continuous μ) (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContinuousOn (ordinaryChartMetric p G) (c).target)
    (hPos : ∀ q : M, ∀ v : E, v ≠ 0 → 0 < G q v v)
    (r : ℝ) (s : Set ℝ)
    (hy : ∀ t ∈ s, ordinaryFixedPointChartCircle p e r (-t) ∈ (c).target)
    (hx : ∀ t ∈ s, actualNativeRadianField (E := E) (actualClockwiseNativeCircle p e r t) ≠ 0) :
    ContinuousOn (actualClockwisePrimitiveCoeff p e μ G r) s := by
  let y : ℝ → E := fun t => ordinaryFixedPointChartCircle p e r (-t)
  let v : ℝ → E := fun t => r • e.symm (Complex.I * ordinaryUnitClock (-t))
  let g := ordinaryChartMetric p G ∘ y
  let x := actualRadianChartField p ∘ y
  have hyC : Continuous y := by
    unfold y ordinaryFixedPointChartCircle ordinaryUnitClock
    fun_prop
  have hvC : Continuous v := by
    unfold v ordinaryUnitClock
    fun_prop
  have hX : ContinuousOn (actualRadianChartField p) (c).target :=
    fun q hq => (actualRadianChartField_smoothAt_target p hA q hq).continuousAt.continuousWithinAt
  have hxC : ContinuousOn x s := hX.comp hyC.continuousOn hy
  have hgC : ContinuousOn g s := hG.comp hyC.continuousOn hy
  have hμC : ContinuousOn (fun t => μ ((c).symm (y t))) s :=
    hμ.comp_continuousOn ((continuousOn_extChartAt_symm (I := IE) p).comp hyC.continuousOn hy)
  have hDen (t : ℝ) (ht : t ∈ s) : 0 < g t (x t) (x t) := by
    change 0 < ordinaryChartMetric p G (y t) (actualRadianChartField p (y t))
      (actualRadianChartField p (y t))
    rw [ordinaryChartMetric_apply,ordinaryChartInverseD_map_radianField p hA _ (hy t ht)]
    exact hPos _ _ (hx t ht)
  have hc : ContinuousOn (fun t => μ ((c).symm (y t)) * (g t (x t) (v t) / g t (x t) (x t))) s :=
    hμC.mul (((hgC.clm_apply hxC).clm_apply hvC.continuousOn).div
      ((hgC.clm_apply hxC).clm_apply hxC) (fun t ht => (hDen t ht).ne'))
  apply hc.congr
  intro t ht
  change -(μ (actualClockwiseNativeCircle p e r t) *
    actualNativeNormalizedCovector G (actualClockwiseNativeCircle p e r t)
    ((show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1)) = _
  rw [actualClockwiseNativeCircle_velocity p e r t (hy t ht),map_neg,mul_neg,neg_neg,
    ordinaryNativeFixedPointCircle_velocity p e r (-t) (hy t ht)]
  change μ ((c).symm (y t)) * actualNativeNormalizedCovector G ((c).symm (y t))
    (ordinaryChartInverseD p (y t) (v t)) = _
  rw [actualNativeNormalizedCovector_pullback p hA G _ (hy t ht)]
  rfl

#print axioms actualRadianChartField_smoothAt_target
#print axioms actualClockwisePrimitiveCoeff_continuousOn
end CannasHarness.Smooth.HW23ActualFixedRadiusBoundaryContinuity
