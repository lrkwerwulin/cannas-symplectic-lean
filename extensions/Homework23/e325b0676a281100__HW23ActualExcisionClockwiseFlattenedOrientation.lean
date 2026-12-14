import CannasHarness.HW23ActualExcisionHalfspace
import CannasHarness.HW23ActualHalfspaceOverlap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The actual clockwise velocity and the actual outward radial
direction in the same genuine smooth half-plane flattening chart.
The signs are read in the native real model, not on a formal copy
of the boundary. Nothing about Stokes or integration is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
noncomputable section
open Set Topology Metric Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualExcisionClockwiseFlattenedOrientation
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualExcisionHalfspace
open CannasHarness.Smooth.HW23ActualHalfspaceOverlap

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [ProperSpace E] [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)

/-- At every actual clockwise chart-circle point of the true
simultaneous excision, a real native half-plane flattening has the
outward radial vector in the negative normal direction and the
genuine clockwise velocity in the negative boundary direction.
Their outward-first determinant in the flattening is (2r^2>0). -/
theorem actualExcision_clockwiseNativeFlattenedOrientation
    (hF : (actualSurfaceFixedSet M).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
      ∀ p ∈ actualSurfaceFixedSet M, ∀ t : ℝ,
        let q := actualClockwiseNativeCircle p e r t
        let y := ordinaryFixedPointChartCircle p e r (-t)
        let a := ordinaryUnitClock (-t)
        ∃ H : OpenPartialHomeomorph M P,
          q ∈ H.source ∧ H q = (0,0) ∧
          ContMDiffOn IE IP ∞ H H.source ∧ ContMDiffOn IP IE ∞ H.symm H.target ∧
          IsHalfspaceChartFor (actualFiniteFixedExcision (E := E) r) H ∧
          (let D : E →L[ℝ] P := mfderiv IE IP H q
           let o := D (-(ordinaryChartInverseD p y (e.symm a)))
           let b := D ((show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1)
           o = (-2*r,0) ∧ b = (0,-r) ∧
           Matrix.det !![o.1,b.1;o.2,b.2] = 2*r^2 ∧
           0 < Matrix.det !![o.1,b.1;o.2,b.2]) := by
  obtain ⟨s,hs,hS⟩ := actualFiniteFixedDisks_commonRadius (E := E) hF
  obtain ⟨u,hu,hU⟩ := actualExcision_localHalfspace hF e
  refine ⟨min s u,lt_min hs hu,?_⟩
  intro r hr hR p hp t
  have hrs : r ≤ s := (hR.trans_le (min_le_left _ _)).le
  have hru : r < u := hR.trans_le (min_le_right _ _)
  obtain ⟨H,hq,h0,hSm,hInv,hAxes,hSide⟩ := hU r hr hru p hp t
  let y := ordinaryFixedPointChartCircle p e r (-t)
  let c := extChartAt IE p
  let a := ordinaryUnitClock (-t)
  let q := actualClockwiseNativeCircle p e r t
  let D : E →L[ℝ] P := mfderiv IE IP H q
  have hyClosed : y ∈ closedBall (c p) r := by
    apply mem_closedBall.mpr
    change dist (c p+r • e.symm a) (c p) ≤ r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      e.symm.norm_map,ordinaryUnitClock_norm,mul_one]
  have hy : y ∈ c.target := ((hS r hr hrs).2 p hp).1 hyClosed
  have hVel := actualClockwiseNativeCircle_velocity p e r t hy
  rw [ordinaryNativeFixedPointCircle_velocity p e r (-t) hy] at hVel
  change (show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1 =
    -(ordinaryChartInverseD p y (r • e.symm (Complex.I*a))) at hVel
  obtain ⟨hN,hT⟩ := hAxes
  change D (ordinaryChartInverseD p y (e.symm a)) = (2*r,0) at hN
  change D (ordinaryChartInverseD p y (e.symm (Complex.I*a))) = (0,1) at hT
  let o := D (-(ordinaryChartInverseD p y (e.symm a)))
  let b := D ((show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1)
  have ho : o = (-2*r,0) := by
    change D (-(ordinaryChartInverseD p y (e.symm a))) = _
    rw [map_neg,hN]
    apply Prod.ext
    · change -(2*r) = -2*r
      ring
    · simp
  have hb : b = (0,-r) := by
    change D (((show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1)) = _
    rw [hVel,map_neg,map_smul,map_smul,hT]
    apply Prod.ext <;> simp
  refine ⟨H,hq,h0,hSm,hInv,fun v hv => (hSide v hv).2.2,?_⟩
  change o = (-2*r,0) ∧ b = (0,-r) ∧
    Matrix.det !![o.1,b.1;o.2,b.2] = 2*r^2 ∧ 0 < Matrix.det !![o.1,b.1;o.2,b.2]
  refine ⟨ho,hb,?_,?_⟩
  · rw [ho,hb,Matrix.det_fin_two_of]
    change (-2*r)*(-r) - 0*0 = 2*r^2
    ring
  · rw [ho,hb,Matrix.det_fin_two_of]
    change 0 < (-2*r)*(-r) - 0*0
    nlinarith only [mul_pos hr hr]

#print axioms actualExcision_clockwiseNativeFlattenedOrientation
end CannasHarness.Smooth.HW23ActualExcisionClockwiseFlattenedOrientation
