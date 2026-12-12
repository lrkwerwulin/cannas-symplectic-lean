import CannasHarness.Chapter05SoleZeroLocalLoopComparison

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology unitInterval
namespace CannasHarness.Ch05LocalLoopComparisonRawGate
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05PuncturedPlanePathCancellation Ch05ActualBoundaryDisplacementLoop
  Ch05DeckClassBoundaryNullhomotopy Ch05AnnulusUniqueLiftZero
  Ch05FundamentalRectangleBoundaryTrace Ch05NativeRectangleShrink Ch05SoleZeroLocalLoopComparison

theorem RAW_exact_same_deck_local_loop {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hz : z ∈ annulusInterior) (hf : e z = z) (hu : ∀ p, e p = p → p = z) :
    ∃ d : SoleFixedDeckRectangle F z, annulusCover d.center = z ∧
      (integerShiftedLift F d.shift).toFun d.center = d.center ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (s : I) (hs : 0 < (s : ℝ)), (s : ℝ) < 1 ∧
          (∀ t : I, shrinkFrom d.center (s, fundamentalTrace d.seam t) ∈
            Metric.ball d.center ε ∩ stripInterior) ∧
          Nonempty (LoopHomotopy
            (fundamentalBoundaryDisplacementLoop (integerShiftedLift F d.shift) d.seam
              d.bottom_nonzero d.top_nonzero d.seam_nonzero).toContinuousMap
              (scaledDisplacementLoop d s hs)) ∧
          Nonempty (LoopHomotopy (scaledDisplacementLoop d s hs)
            (ContinuousMap.const I (boundaryBaseVector d))) := by
  obtain ⟨d, H⟩ := original_unique_interior_fix_has_local_null_loops F he hz hf hu
  refine ⟨d, d.centerProjects, d.fixed_center, fun ε hε => ?_⟩
  obtain ⟨s, hs, hs₁, Hnear, Hnull⟩ := H ε hε
  refine ⟨s, hs, hs₁, Hnear, ?_, Hnull⟩
  rw [← unscaledDisplacementLoop_eq_original d]
  exact ⟨scaledDisplacementComparison d s hs⟩

theorem RAW_every_slice_closed_in_punctured_plane {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z)
    (s : I) (hs : 0 < (s : ℝ)) :
    ∃ H : (scaledDisplacementLoop d 1 (by norm_num)).Homotopy (scaledDisplacementLoop d s hs),
      ∀ t : I, H (t, 0) = H (t, 1) := by
  let G := scaledDisplacementComparison d s hs
  exact ⟨G.homotopy, G.ends_equal⟩

theorem RAW_exact_displacement_of_smaller_oriented_rectangle
    {e : ClosedAnnulus → ClosedAnnulus} {F : ActualLift e} {z : ClosedAnnulus}
    (d : SoleFixedDeckRectangle F z) (s : I) (hs : 0 < (s : ℝ)) (t : I) :
    (scaledDisplacementLoop d s hs t : ℝ × ℝ) =
      displacement (integerShiftedLift F d.shift)
        (rectangleTrace (mixReal d.center.1 d.seam s) (mixReal d.center.1 (d.seam + 1) s)
          (mixRadius d.center.2 bottomRadius s) (mixRadius d.center.2 topRadius s) t) :=
  scaledDisplacementLoop_exact_small_rectangle d s hs t

#print axioms RAW_exact_same_deck_local_loop
#print axioms RAW_every_slice_closed_in_punctured_plane
#print axioms RAW_exact_displacement_of_smaller_oriented_rectangle
end CannasHarness.Ch05LocalLoopComparisonRawGate
