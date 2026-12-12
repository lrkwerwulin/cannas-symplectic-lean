import CannasHarness.Chapter05NativePlaneDisplacementAngle
import CannasHarness.Chapter05SoleZeroLocalLoopComparison

/-! The already verified genuine loop nullhomotopy for the correct deck
class implies integer index zero on each literal small original
rectangle. This contains no inference about a whole-plane Jordan
domain or about any other deck class. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05LocalDisplacementWindingZero
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics Ch05AnnulusUniqueLiftZero
  Ch05FundamentalRectangleBoundaryTrace Ch05NativeRectangleShrink Ch05SoleZeroLocalLoopComparison

theorem angularVariation_puncturedLoopHomotopy {f g : C(I, PuncturedPlane)}
    (H : LoopHomotopy f g) :
    angularVariation (planeAngle.comp f) = angularVariation (planeAngle.comp g) := by
  let C : C(I × I, TurnCircle) := planeAngle.comp H.homotopy.toContinuousMap
  have hC (t : I) : C (t, 0) = C (t, 1) := congrArg planeAngle (H.ends_equal t)
  have h0 : angularSlice C 0 = planeAngle.comp f := by
    ext t
    exact congrArg planeAngle (H.homotopy.apply_zero t)
  have h1 : angularSlice C 1 = planeAngle.comp g := by
    ext t
    exact congrArg planeAngle (H.homotopy.apply_one t)
  have h := angularVariation_family_constant_difference C
    (fun t => by rw [hC t, hC 0, sub_self, sub_self]) 0 1
  rwa [h0, h1] at h

theorem scaled_displacement_winding_zero {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z)
    (s : I) (hs : 0 < (s : ℝ)) :
    ∃ h : (planeAngle.comp (scaledDisplacementLoop d s hs)) 0 =
          (planeAngle.comp (scaledDisplacementLoop d s hs)) 1,
      nativeWinding (planeAngle.comp (scaledDisplacementLoop d s hs)) h = 0 := by
  obtain ⟨H⟩ := scaled_displacement_loop_null d s hs
  let D := planeAngle.comp (scaledDisplacementLoop d s hs)
  have h : D 0 = D 1 := by
    change planeAngle (scaledDisplacementLoop d s hs 0) =
      planeAngle (scaledDisplacementLoop d s hs 1)
    rw [← H.homotopy.apply_zero 0, ← H.homotopy.apply_zero 1, H.ends_equal 0]
  have hconst : planeAngle.comp (ContinuousMap.const I (boundaryBaseVector d)) =
      ContinuousMap.const I (planeAngle (boundaryBaseVector d)) := by ext t; rfl
  have hv := angularVariation_puncturedLoopHomotopy H
  rw [hconst, angularVariation_const] at hv
  refine ⟨h, ?_⟩
  have hz : (nativeWinding D h : ℝ) = 0 := (nativeWinding_cast D h).trans hv
  exact_mod_cast hz

/-- For the original map with exactly one fixed point, the real small
rectangle loops at the exact fixing lift class have actual winding zero. -/
theorem original_unique_interior_fix_has_local_zero_winding {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hzi : z ∈ annulusInterior) (hf : e z = z) (hu : ∀ p, e p = p → p = z) :
    ∃ d : SoleFixedDeckRectangle F z, ∀ ε : ℝ, 0 < ε →
      ∃ (s : I) (hs : 0 < (s : ℝ)), (s : ℝ) < 1 ∧
        (∀ t : I, shrinkFrom d.center (s, fundamentalTrace d.seam t) ∈
          Metric.ball d.center ε ∩ stripInterior) ∧
        ∃ h : (planeAngle.comp (scaledDisplacementLoop d s hs)) 0 =
              (planeAngle.comp (scaledDisplacementLoop d s hs)) 1,
          nativeWinding (planeAngle.comp (scaledDisplacementLoop d s hs)) h = 0 := by
  obtain ⟨d, hd⟩ := original_unique_interior_fix_has_local_null_loops F he hzi hf hu
  refine ⟨d, fun ε hε => ?_⟩
  obtain ⟨s, hs, hsl, hnear, _⟩ := hd ε hε
  exact ⟨s, hs, hsl, hnear, scaled_displacement_winding_zero d s hs⟩

#print axioms angularVariation_puncturedLoopHomotopy
#print axioms scaled_displacement_winding_zero
#print axioms original_unique_interior_fix_has_local_zero_winding
end CannasHarness.Ch05LocalDisplacementWindingZero
