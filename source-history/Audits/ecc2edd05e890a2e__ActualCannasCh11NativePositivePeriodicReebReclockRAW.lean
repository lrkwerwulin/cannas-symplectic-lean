import CannasHarness.Chapter11ActualS3NativePositivePeriodicReebReclock

/-! Literal independent check of printed p.66 positive normalization
and finite signed old-clock integration, with the actual Reeb equations
only when the original primitive and positivity are supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function TopologicalSpace
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch11ActualS3Stereo
  CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
  CannasHarness.Smooth.Ch11ActualS3RadialTwo
  CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Cannas.ActualCoisotropicAffine

theorem raw_actual_s3_positive_normalization_reeb_equations_and_periodic_orbits
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hμ : ∀ p, γ p ≠ 0) (hpos : ∀ p, 0 < α p (V p)) :
    let R : ActualS3NativeTangentField := fun p => ((α p (V p))⁻¹ : ℝ) • V p
    let B := actualS3NativeVolumeContraction γ V
    (∀ p, α p (R p) = 1) ∧
    (∀ p u, B p ![R p,u] = 0) ∧
    (∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) ∧
    (ActualS3NativeNonconstantPeriodicTrajectoryExists V ↔
      ActualS3NativeNonconstantPeriodicTrajectoryExists R) := by
  have h := actual_s3_native_positive_primitive_gives_same_normalized_reeb_and_contact_volume
    α γ V hα hγ hV hEq hμ hpos
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.2.1,
    actual_s3_native_positive_normalization_preserves_periodic_trajectory_existence α V hα hV hpos⟩

theorem raw_actual_s3_trajectory_new_period_is_literal_signed_clock
    (α : NativeCotangentField) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hpos : ∀ p, 0 < α p (V p))
    {g : ℝ → S3} {P : ℝ} (hg : ActualS3NativeTrajectory V g)
    (hperiod : Periodic g P) (hP : 0 < P) :
    let clock := markedEndpointIntegral (fun t => α (g t) (V (g t))) 0
    ∃ η : ℝ → S3,
      ActualS3NativeTrajectory (fun p => ((α p (V p))⁻¹ : ℝ) • V p) η ∧
      Periodic η (clock P) ∧ 0 < clock P ∧
      (∀ t, η (clock t) = g t) ∧
      Set.range η = Set.range g ∧ η 0 = g 0 :=
  actual_s3_native_positive_trajectory_turns_into_normalized_reeb α V hα hV hpos hg hperiod hP

#print axioms raw_actual_s3_positive_normalization_reeb_equations_and_periodic_orbits
#print axioms raw_actual_s3_trajectory_new_period_is_literal_signed_clock
