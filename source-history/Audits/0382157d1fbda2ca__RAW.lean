import CannasHarness.Chapter05BrownPrefixModificationConsequences
import CannasHarness.Chapter05OriginalBoundaryAwareZeroWinding
import CannasHarness.Chapter05JordanEuclideanCoordinateBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05BrownPrefixRaw
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop
  Ch05BrownPrefixFreeNeighborhood Ch05JordanEuclideanCoordinateBridge
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation
  Ch05OriginalLiftAllLoopWindingZero Ch05OriginalBoundaryAwareZeroWinding

theorem actual_first_contact_has_free_prefix_and_euclidean_jordan_input
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) (F : FirstArcContact g α) :
    (∃ (s : I) (U : Set Plane), α s = firstContactPoint F ∧ s < 1 ∧ IsOpen U ∧
      prefixTrace α s ⊆ U ∧ Disjoint U (g '' U) ∧ Disjoint U (previousOrbitArcs α F.iterate)) ∧
    (∃ (q : Plane) (L : Path q q), (∀ y ∈ range L, g y ≠ y) ∧
      ContinuousOn (actualEuclideanLoopOnReal L) I ∧
      actualEuclideanLoopOnReal L 0 = actualEuclideanLoopOnReal L 1 ∧
      InjOn (actualEuclideanLoopOnReal L) (Ico 0 1) ∧
      actualEuclideanLoopOnReal L '' I = euclideanCoordinate '' range L) := by
  refine ⟨actual_firstContact_prefix_has_free_open_neighborhood hα h2 F, ?_⟩
  obtain ⟨q,L,hi,hfree,_⟩ := actual_translation_arc_first_return_gives_jordan_curve hα F
  exact ⟨q,L,hfree,actual_euclidean_loop_matches_jordan_input L hi⟩

theorem opposite_twist_zero_index_even_when_the_designated_singleton_is_on_boundary
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hu : ∀ x, e x = x → x = z) (ht : StrictOppositeTwistOnActualEdges F)
    (L : C(I,Plane)) (hL : L 0 = L 1) (hn : ∀ s, planeExtend F.toFun (L s) ≠ L s) :
    let W := planeLoopAngle (planeExtend F.toFun) (continuous_planeExtend F.continuous_toFun) L hn
    ∃ h : W 0 = W 1, nativeWinding W h = 0 :=
  original_opposite_twist_all_loop_winding_zero_at_most_one F he hu ht L hL hn

#print axioms actual_first_contact_has_free_prefix_and_euclidean_jordan_input
#print axioms opposite_twist_zero_index_even_when_the_designated_singleton_is_on_boundary
end CannasHarness.Ch05BrownPrefixRaw
