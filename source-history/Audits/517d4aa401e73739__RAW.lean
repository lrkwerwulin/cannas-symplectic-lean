import CannasHarness.Chapter21ActualHW16HermitianOrbitNativeGluing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix Matrix.Norms.Operator Manifold Topology
open CannasHarness.Smooth.Ch21HW16

namespace CannasHarness.Audit.HW16_3_Native
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

theorem rawActualCompactNativeOrbitManifold (ξ : H) :
    letI := hw16OrbitNativeChartedSpace ξ
    CompactSpace (MulAction.orbit U ξ) ∧
    IsManifold (𝓘(ℝ, hw16LiftableOrbitVelocities ξ)) ∞ (MulAction.orbit U ξ) ∧
    ContMDiff (𝓘(ℝ, hw16LiftableOrbitVelocities ξ)) (𝓘(ℝ, ↥H)) ∞
      (fun y : MulAction.orbit U ξ => (y:H)) ∧
    Topology.IsEmbedding (fun y : MulAction.orbit U ξ => (y:H)) :=
  ⟨hw16OrbitNativeCompactSpace ξ,homework16_3_actual_orbit_isManifold ξ,
    hw16OrbitNative_inclusion_contMDiff ξ,hw16OrbitNative_inclusion_isEmbedding ξ⟩

theorem rawActualNativeChartLift (ξ : H) (y : MulAction.orbit U ξ) :
    letI := hw16OrbitNativeChartedSpace ξ
    ∀ x ∈ (chartAt (hw16LiftableOrbitVelocities ξ) y).target,
      ∃ A : U,
        (((chartAt (hw16LiftableOrbitVelocities ξ) y).symm x : H):M) =
          (A:M)*(ξ:M)*(A:M)⁻¹ := by
  letI := hw16OrbitNativeChartedSpace ξ
  intro x hx
  change x ∈ (hw16OrbitNativeChart ξ y).target at hx
  let P := hw16OrbitSelectedPatch ξ y
  let v := hw16OrbitNativeModelTransport ξ y x
  have hv := (hw16OrbitNativeChart_target_iff ξ y x).mp hx
  refine ⟨P.coordinateLift v,?_⟩
  change (((hw16OrbitNativeChart ξ y).symm x:H):M) =
    (P.coordinateLift v:M)*(ξ:M)*(P.coordinateLift v:M)⁻¹
  rw [hw16OrbitNativeChart_symm_ambient ξ y x hx,← hw16UnitaryConjugate_eq_inverse]
  have h := P.lift_represents (P.coordinateMap v) (P.coordinateMap_mem_target v hv)
    (P.coordinateMap_mem_orbit v hv)
  exact congrArg Subtype.val h.symm

theorem rawNativeCoordinateIsExactClosedAndIntrinsic (ξ : H) (y : MulAction.orbit U ξ) :
    letI := hw16OrbitNativeChartedSpace ξ
    ContDiffOn ℝ ∞ (hw16OrbitNativeChartTwoForm ξ y) (chartAt (hw16LiftableOrbitVelocities ξ) y).target ∧
    ∀ (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (chartAt (hw16LiftableOrbitVelocities ξ) y).target),
      extDeriv (hw16OrbitNativeChartPotential ξ y) x = hw16OrbitNativeChartTwoForm ξ y x ∧
      extDeriv (hw16OrbitNativeChartTwoForm ξ y) x = 0 ∧
      Function.Bijective (hw16OrbitNativeChartTangent ξ y x hx) ∧
      ∀ v w : hw16LiftableOrbitVelocities ξ,
        hw16OrbitNativeChartTwoForm ξ y x ![v,w] =
          hw16ActualHermitianOrbitTwoForm ξ ((chartAt (hw16LiftableOrbitVelocities ξ) y).symm x)
            (hw16OrbitNativeChartTangent ξ y x hx v) (hw16OrbitNativeChartTangent ξ y x hx w) :=
  ⟨hw16OrbitNativeChartTwoForm_smooth ξ y,fun x hx =>
    ⟨hw16OrbitNativeChartTwoForm_exact ξ y x hx,hw16OrbitNativeChartTwoForm_closed ξ y x hx,
      hw16OrbitNativeChartTangent_bijective ξ y x hx,
      hw16OrbitNativeChartTwoForm_eq_intrinsic ξ y x hx⟩⟩

theorem rawNativeActualTransitionPullback (ξ : H) (y z : MulAction.orbit U ξ) :
    letI := hw16OrbitNativeChartedSpace ξ
    let e := (chartAt (hw16LiftableOrbitVelocities ξ) y).symm.trans
      (chartAt (hw16LiftableOrbitVelocities ξ) z)
    ∀ x ∈ e.source, ∀ v w : hw16LiftableOrbitVelocities ξ,
      hw16OrbitNativeChartTwoForm ξ z (e x) ![fderiv ℝ e x v,fderiv ℝ e x w] =
        hw16OrbitNativeChartTwoForm ξ y x ![v,w] :=
  fun x hx v w => hw16OrbitNativeTransition_preserves_twoForm ξ y z x hx v w

#print axioms rawActualCompactNativeOrbitManifold
#print axioms rawActualNativeChartLift
#print axioms rawNativeCoordinateIsExactClosedAndIntrinsic
#print axioms rawNativeActualTransitionPullback
end CannasHarness.Audit.HW16_3_Native
