import CannasHarness.Chapter05TwoCycleObstructionOriginalUniqueness
import CannasHarness.Chapter05CompactConjugacyWindingTransfer
import CannasHarness.Chapter05CountableActualPlaneFixedSet

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05GlobalZeroWindingRaw
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics Ch05ActualPeriodicFreeDiskChain
  Ch05OriginalPerturbedPlaneDynamics Ch05CountableActualPlaneFixedSet
  Ch05ActualBoundaryDisplacementLoop Ch05DeckClassBoundaryNullhomotopy
open Ch05NativeTranslationArcAtPeriodicPoint Ch05FirstContactTranslationArc
  Ch05LiteralStripPlaneExtension Ch05NativeFirstContactJordanLoop
  Ch05OriginalLiftAllLoopWindingZero Ch05TwoCycleObstructionOriginalUniqueness

theorem actual_disk_chain_with_original_uniqueness_forces_general_contact_and_zero_index
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hzi : z ∈ annulusInterior) (hu : ∀ p, e p = p → p = z)
    (B : PeriodicNativeFreeDiskChain F) :
    ∃ (f : Plane ≃ₜ Plane) (m p : Plane) (α : Path p (f p)),
      TranslationArcAt m p α ∧ f (f p) ≠ p ∧ Nonempty (FirstArcContact f α) ∧
      ∃ (q : Plane) (L : Path q q), InjOn L (Iio (1 : I)) ∧
        ∃ J : C(Circle,Plane), IsClosedEmbedding J ∧ range J = range L ∧
        ∃ (hn : ∀ t, f (L t) ≠ L t),
          let W := planeLoopAngle f f.continuous L.toContinuousMap hn
          ∃ h : W 0 = W 1, nativeWinding W h = 0 := by
  obtain ⟨K,G,m,n,hK,hKi,hG,hGi,h₀,hOff,hfix,hn,hper,hm⟩ :=
    actual_chain_realizes_plane_perturbed_periodic_orbit e F he B
  have hb := original_boundary_free_of_unique_interior_fix hzi hu
  have hNbd (r : ClosedStrip) (hr : r.2 = bottomRadius ∨ r.2 = topRadius) : F.toFun r ≠ r := by
    intro hf
    have h := (F.projects r).symm.trans (congrArg annulusCover hf)
    rcases hr with (hr|hr)
    · cases r with
      | mk a b =>
        change b = bottomRadius at hr
        subst b
        exact hb.1 _ h
    · cases r with
      | mk a b =>
        change b = topRadius at hr
        subst b
        exact hb.2 _ h
  have hc : (planeFixedSet (G 1)).Countable :=
    (actual_plane_fixedSet_countable F he hNbd z hu).mono (fun q h => (hfix 1 q).mp h)
  obtain ⟨A,hAm,hAf,p,α,ha⟩ := conjugate_has_actual_translation_arc (G 1) m hc hm
  let f : Plane ≃ₜ Plane := (A.symm.trans (G 1)).trans A
  have hs : Semiconj A (G 1) f := by
    intro q
    change A (G 1 q) = A (G 1 (A.symm (A q)))
    rw [A.symm_apply_apply]
  have hfp : (f : Plane → Plane)^[n] m = m := by
    have h := hs.iterate_right n m
    rw [hper, hAm] at h
    exact h.symm
  have hnc := original_unique_fixed_rules_out_two_cycle_translation_arc_return
    e F he hzi hu G hG h₀ hfix A ha
  obtain ⟨C⟩ := first_contact_from_actual_periodic_point f α ha.2.1 hn hfp
  obtain ⟨q,L,hl,hN,J,hJ,hJR⟩ := actual_translation_arc_first_return_gives_jordan_curve ha C
  have hp (s : I) : f (L s) ≠ L s := hN _ (mem_range_self s)
  refine ⟨f,m,p,α,ha,hnc,⟨C⟩,q,L,hl,J,hJ,hJR,hp,?_⟩
  exact any_conjugate_actual_perturbation_all_loop_winding_zero F he hzi hu G hG h₀ hfix A
    L.toContinuousMap (L.source.trans L.target.symm) hp

#print axioms actual_disk_chain_with_original_uniqueness_forces_general_contact_and_zero_index
end CannasHarness.Ch05GlobalZeroWindingRaw
