import CannasHarness.Chapter05ActualBrownCyclicJordanBoundary
import CannasHarness.Chapter05TwoCycleObstructionOriginalUniqueness
import CannasHarness.Chapter05OriginalBoundaryAwareZeroWinding

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeBrownCropsRaw
open Set Function Topology Metric unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop
  Ch05NativeRadialArcStraightening Ch05ActualRadialTranslationArcWitness
  Ch05ActualBrownFirstCrop Ch05ActualBrownFinalCrop Ch05ActualBrownDoubleCrop
  Ch05ActualBrownCyclicJordanBoundary Ch05TwoCycleObstructionOriginalUniqueness
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics Ch05ActualPeriodicFreeDiskChain
  Ch05OriginalPerturbedPlaneDynamics Ch05CountableActualPlaneFixedSet
  Ch05OriginalBoundaryAwareZeroWinding Ch05NativeWindingAndVariation Ch05OriginalLiftAllLoopWindingZero

theorem original_actual_disk_chain_supplies_real_brown_crops_and_exact_cyclic_jordan
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e) (ht : StrictOppositeTwistOnActualEdges F)
    {z : ClosedAnnulus} (hzi : z ∈ annulusInterior) (hu : ∀ p, e p = p → p = z)
    (C : PeriodicNativeFreeDiskChain F) :
    ∃ (g : Plane ≃ₜ Plane) (m p : Plane) (r : ℝ)
      (F₁ : FirstArcContact g (nativeRadialArc m p (g p)))
      (B : FirstBrownCrop F₁) (D : FinalBrownCrop B),
      0 < r ∧ p ∈ sphere m r ∧ g p ∈ sphere m r ∧
      g (g p) ≠ p ∧ TranslationArcAt m p (nativeRadialArc m p (g p)) ∧
      (D.doubleModified : Plane → Plane)^[F₁.iterate + 1] B.croppedPoint = B.croppedPoint ∧
      (∀ y, D.doubleModified y = y ↔ g y = y) ∧
      ∃ L : Path (firstContactPoint F₁) (firstContactPoint F₁),
        range L = (⋃ i ∈ Finset.range (F₁.iterate + 1),
          (D.doubleModified : Plane → Plane)^[i] '' B.cropped) ∧
        (∀ x ∈ range L, D.doubleModified x ≠ x) ∧
        ∃ J : C(Circle,Plane), IsClosedEmbedding J ∧ range J = range L := by
  obtain ⟨K,G,m,n,hK,hKi,hG,hGi,h₀,hOff,hDf,hn,hper,hm⟩ :=
    actual_chain_realizes_plane_perturbed_periodic_orbit e F he C
  have hcount : (planeFixedSet (G 1)).Countable :=
    (actual_plane_fixedSet_countable F he (strict_opposite_twist_chosen_lift_has_no_boundary_fix F ht) z hu).mono
      (fun q h => (hDf 1 q).mp h)
  obtain ⟨A,hAm,hAf,r,p,hr,hrp,hrq,hα,⟨T⟩⟩ :=
    conjugate_has_exact_radial_translation_arc_and_chart (G 1) m hcount hm
  let g : Plane ≃ₜ Plane := (A.symm.trans (G 1)).trans A
  let α := nativeRadialArc m p (g p)
  have hsg : Semiconj A (G 1) g := by
    intro q
    change A (G 1 q) = A (G 1 (A.symm (A q)))
    rw [A.symm_apply_apply]
  have hgp : (g : Plane → Plane)^[n] m = m := by
    have h := hsg.iterate_right n m
    rw [hper,hAm] at h
    exact h.symm
  have h2 := original_unique_fixed_rules_out_two_cycle_translation_arc_return
    e F he hzi hu G hG h₀ hDf A hα
  obtain ⟨D₀⟩ := first_contact_from_actual_periodic_point g α hα.2.1 hn hgp
  obtain ⟨B,⟨D⟩⟩ := actual_brown_both_crops_exist hα h2 D₀ T
  obtain ⟨L,_,hR,hfree,J,hJ,hJR⟩ := doubly_cropped_arc_orbit_is_exact_first_contact_jordan hα h2 D
  exact ⟨g,m,p,r,D₀,B,D,hr,hrp,hrq,h2,hα,D.double_modified_closed_cut_endpoint,
    D.both_modifications_preserve_original_fixed_points,L,hR,hfree,J,hJ,hJR⟩

theorem both_real_crops_keep_the_original_raw_loop_variation
    {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)} {F : FirstArcContact g α}
    {B : FirstBrownCrop F} (D : FinalBrownCrop B)
    (L : C(I,Plane)) (hL : L 0 = L 1) (hN : ∀ s, g (L s) ≠ L s)
    (hp : ∀ s, D.doubleModified (L s) ≠ L s) :
    angularVariation (planeLoopAngle g g.continuous L hN) =
      angularVariation (planeLoopAngle D.doubleModified D.doubleModified.continuous L hp) :=
  D.both_modifications_preserve_every_loop_variation L hL hN hp

#print axioms original_actual_disk_chain_supplies_real_brown_crops_and_exact_cyclic_jordan
#print axioms both_real_crops_keep_the_original_raw_loop_variation
end CannasHarness.Ch05NativeBrownCropsRaw
