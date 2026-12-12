import CannasHarness.Chapter05TwoCycleDisplacementWinding
import CannasHarness.Chapter05RoundDiskBoundaryIndex
import CannasHarness.Chapter05LocalDisplacementWindingZero
import CannasHarness.Chapter05ActualPlaneLiftIsotopy

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeWindingRaw
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05NativeFirstContactJordanLoop Ch05SimpleLoopCircleEmbedding Ch05TwoCycleDisplacementWinding
  Ch05RoundDiskBoundaryIndex Ch05LocalDisplacementWindingZero
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics Ch05ActualPlaneLiftIsotopy
  Ch05AnnulusUniqueLiftZero Ch05FundamentalRectangleBoundaryTrace
  Ch05NativeRectangleShrink Ch05SoleZeroLocalLoopComparison

theorem original_perturbed_two_cycle_has_actual_jordan_loop_of_nonzero_index
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (G : ℝ → Plane ≃ₜ Plane)
    (hG : Continuous (fun v : ℝ × Plane => G v.1 v.2))
    (h0 : ∀ p, G 0 p = planeExtend F.toFun p)
    (A : Plane ≃ₜ Plane) {m p : Plane}
    {α : Path p (((A.symm.trans (G 1)).trans A) p)}
    (ha : TranslationArcAt m p α)
    (h2 : ((A.symm.trans (G 1)).trans A) (((A.symm.trans (G 1)).trans A) p) = p) :
    let g : Plane ≃ₜ Plane := (A.symm.trans (G 1)).trans A
    let B : Path (g p) p := (α.map g.continuous).cast rfl h2.symm
    let L : Path p p := α.trans B
    ∃ (hL : ∀ t, g (L t) ≠ L t)
      (hW : displacementAngleAlong g L hL 0 = displacementAngleAlong g L hL 1)
      (J : C(Circle, Plane)), IsClosedEmbedding J ∧ range J = range α ∪ g '' range α ∧
      nativeWinding (displacementAngleAlong g L hL) hW ≠ 0 := by
  let g : Plane ≃ₜ Plane := (A.symm.trans (G 1)).trans A
  let B : Path (g p) p := (α.map g.continuous).cast rfl h2.symm
  let L : Path p p := α.trans B
  obtain ⟨H, hH, hH0, hH1⟩ := actual_perturbed_plane_has_identity_path e F he G hG h0
  let K : I → Plane ≃ₜ Plane := fun t => (A.symm.trans (H t)).trans A
  have hK : Continuous (fun v : I × Plane => K v.1 v.2) :=
    A.continuous.comp (hH.comp (continuous_fst.prodMk (A.symm.continuous.comp continuous_snd)))
  have hK0 (x : Plane) : K 0 x = x := by
    change A (H 0 (A.symm x)) = x
    rw [hH0, A.apply_symm_apply]
  have hK1 (x : Plane) : K 1 x = g x := by
    change A (H 1 (A.symm x)) = A (G 1 (A.symm x))
    rw [hH1]
  obtain ⟨hL, hW, k, hodd⟩ :=
    actual_two_cycle_jordan_displacement_has_odd_winding ha h2 K hK hK0 hK1
  obtain ⟨hi, himg⟩ := two_cycle_simple_jordan_loop ha h2
  obtain ⟨J, hJ, hJL⟩ := simple_loop_has_actual_jordan_curve L hi
  refine ⟨hL, hW, J, hJ, hJL.trans himg, ?_⟩
  omega

theorem exact_round_disk_model_and_exact_sole_deck_local_result
    (f : Plane → Plane) (hc : Continuous f) (m : Plane) {r : ℝ}
    (hr : 0 < r)
    (hb : ∀ t, ‖planeComplex (f (roundBoundary m r t) - m)‖ ≤ r)
    (hn : ∀ t, f (roundBoundary m r t) ≠ roundBoundary m r t)
    {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z)
    (s : I) (hs : 0 < (s : ℝ)) :
    (∃ h : roundBoundaryDisplacementAngle f hc m r hn 0 =
          roundBoundaryDisplacementAngle f hc m r hn 1,
       nativeWinding (roundBoundaryDisplacementAngle f hc m r hn) h = 1) ∧
    (∃ h : (planeAngle.comp (scaledDisplacementLoop d s hs)) 0 =
          (planeAngle.comp (scaledDisplacementLoop d s hs)) 1,
       nativeWinding (planeAngle.comp (scaledDisplacementLoop d s hs)) h = 0) :=
  ⟨round_boundary_displacement_winding_one f hc m hr hb hn,
    scaled_displacement_winding_zero d s hs⟩

#print axioms original_perturbed_two_cycle_has_actual_jordan_loop_of_nonzero_index
#print axioms exact_round_disk_model_and_exact_sole_deck_local_result
end CannasHarness.Ch05NativeWindingRaw
