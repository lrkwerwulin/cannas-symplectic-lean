import CannasHarness.Chapter05NativeBrownFinalComparison
import CannasHarness.Chapter05OriginalTwistPeriodicDiskChain
import CannasHarness.Chapter05OriginalBoundaryAwareZeroWinding
import CannasHarness.Chapter05ActualRadialTranslationArcWitness
import CannasHarness.Chapter05TwoCycleDisplacementWinding
import CannasHarness.Chapter05ActualPlaneLiftIsotopy
import CannasHarness.Chapter05CountableActualPlaneFixedSet

/-! The literal closed-annulus Poincare–Birkhoff two-fixed-point
conclusion (Cannas, Theorem 5.4), using the actual standard
area measure, actual lift, and opposite signs on its two boundary
lines. The last Brown comparison uses only the actual terminal
arc chart; it does not require a planar Jordan disk supplier. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace CannasHarness.Ch05OriginalNativePoincareBirkhoff
open Set Function Topology MeasureTheory unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OriginalLiftAllLoopWindingZero Ch05PerturbationGlobalWindingTransfer
  Ch05ArbitraryConjugacyZeroWinding Ch05TwoCycleDisplacementWinding
  Ch05LiteralStripPlaneExtension Ch05ActualPlaneLiftIsotopy Ch05NativeTranslationArcAtPeriodicPoint
  Ch05OriginalBoundaryAwareZeroWinding Ch05CountableActualPlaneFixedSet
  Ch05FirstContactTranslationArc Ch05NativeRadialArcStraightening Ch05ActualRadialTranslationArcWitness
  Ch05ActualBrownDoubleCrop Ch05ActualBrownThreeArcOrder Ch05NativeBrownFinalComparison
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics Ch05ActualPeriodicFreeDiskChain
  Ch05OriginalTwistPeriodicDiskChain Ch05OriginalPerturbedPlaneDynamics
  Ch05CanonicalClosedAnnulusIntersection

def allLoopVariationZero (g : Plane ≃ₜ Plane) : Prop :=
  ∀ (L : C(I,Plane)), L 0 = L 1 → ∀ hN : ∀ s,g (L s) ≠ L s,
    angularVariation (planeLoopAngle g g.continuous L hN) = 0

theorem opposite_twist_actual_perturbation_has_all_variations_zero
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hu : ∀ x,e x=x → x=z) (ht : StrictOppositeTwistOnActualEdges F)
    (G : ℝ → Plane ≃ₜ Plane)
    (hG : Continuous (fun v : ℝ × Plane => G v.1 v.2))
    (h₀ : ∀ y,G 0 y=planeExtend F.toFun y)
    (hfix : ∀ t y,G t y=y ↔ planeExtend F.toFun y=y) :
    allLoopVariationZero (G 1) := by
  intro L hL hn
  have hn₀ (s : I) : planeExtend F.toFun (L s) ≠ L s :=
    fun h => hn s ((hfix 1 _).mpr h)
  let D : I × Plane → Plane := fun v => G v.1 v.2
  have hD : Continuous D := hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hN (t s : I) : D (t,L s) ≠ L s := fun h => hn₀ s ((hfix t _).mp h)
  have hv := planeLoopVariation_equal_of_avoiding_family (planeExtend F.toFun) (G 1)
    (continuous_planeExtend F.continuous_toFun) (G 1).continuous D hD h₀ (fun _ => rfl) L hL hN hn₀ hn
  obtain ⟨hc,hz⟩ := original_opposite_twist_all_loop_winding_zero_at_most_one F he hu ht L hL hn₀
  have hz' := nativeWinding_cast _ hc
  rw [hz,Int.cast_zero] at hz'
  exact hv.symm.trans hz'.symm

theorem all_variations_zero_under_native_conjugacy (A g : Plane ≃ₜ Plane)
    (hG : allLoopVariationZero g) : allLoopVariationZero ((A.symm.trans g).trans A) := by
  intro Q hQclose hQ
  let f := (A.symm.trans g).trans A
  let L : C(I,Plane) := ⟨fun t => A.symm (Q t),A.symm.continuous.comp Q.continuous⟩
  have hL : L 0=L 1 := congrArg A.symm hQclose
  have hN (t : I) : g (L t) ≠ L t := by
    intro h
    apply hQ t
    change A (g (L t))=Q t
    rw [h]
    exact A.apply_symm_apply (Q t)
  let Q' : C(I,Plane) := ⟨fun t => A (L t),A.continuous.comp L.continuous⟩
  have hEQ : Q'=Q := by
    apply DFunLike.ext
    intro t
    exact A.apply_symm_apply (Q t)
  have hQ' (t : I) : f (Q' t) ≠ Q' t := by rw [hEQ];exact hQ t
  have hv := planeLoop_zero_under_arbitrary_conjugacy A g L hL hN (hG L hL hN) hQ'
  have he : planeLoopAngle f f.continuous Q' hQ' = planeLoopAngle f f.continuous Q hQ := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change f (Q' t)-Q' t=f (Q t)-Q t
    rw [hEQ]
  change angularVariation (planeLoopAngle f f.continuous Q' hQ')=0 at hv
  rwa [he] at hv

theorem actual_two_cycle_contradicts_all_variations_zero
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (hZ : allLoopVariationZero g)
    (K : I → Plane ≃ₜ Plane) (hK : Continuous (fun v : I × Plane => K v.1 v.2))
    (hK0 : ∀ x,K 0 x=x) (hK1 : ∀ x,K 1 x=g x) :
    g (g p) ≠ p := by
  intro h2
  obtain ⟨hL,hc,k,hodd⟩ :=
    actual_two_cycle_jordan_displacement_has_odd_winding hα h2 K hK hK0 hK1
  let B : Path (g p) p := (α.map g.continuous).cast rfl h2.symm
  let L := α.trans B
  have hclose : L 0=L 1 := L.source.trans L.target.symm
  have hz := hZ L.toContinuousMap hclose hL
  have hW : planeLoopAngle g g.continuous L.toContinuousMap hL =
      displacementAngleAlong g L hL := by ext s;rfl
  rw [hW] at hz
  have hr := nativeWinding_cast _ hc
  rw [hz,hodd] at hr
  have hi : (2*k+1 : ℤ)=0 := by exact_mod_cast hr
  omega

/-- Cannas da Silva, Lectures on Symplectic Geometry, 5.4 (print p.33).
An area-preserving homeomorphism of the literal closed annulus
with either strict opposite boundary twist has two distinct
actual fixed points. No abstract fixed-point-index theorem is
a premise. -/
theorem native_poincare_birkhoff_two_distinct_fixed_points
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e)
    (hμ : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (ht : StrictOppositeTwistOnActualEdges F) :
    ∃ x y : ClosedAnnulus, x ≠ y ∧ e x=x ∧ e y=y := by
  classical
  by_contra hNo
  have hu0 : ∃ z : ClosedAnnulus, ∀ q,e q=q → q=z := by
    by_cases hE : ∃ z,e z=z
    · obtain ⟨z,hz⟩ := hE
      refine ⟨z,fun q hq => ?_⟩
      by_contra hne
      exact hNo ⟨q,z,hne,hq,hz⟩
    · exact ⟨(0,bottomRadius),fun q hq => (hE ⟨q,hq⟩).elim⟩
  obtain ⟨z,hu⟩ := hu0
  obtain ⟨C⟩ := original_twist_at_most_one_fix_gives_periodic_disk_chain e F he hμ ht z hu
  obtain ⟨K,G,m,n,hK,hKi,hG,hGi,h₀,hOff,hfix,hn,hper,hm⟩ :=
    actual_chain_realizes_plane_perturbed_periodic_orbit e F he C
  have hcount : (planeFixedSet (G 1)).Countable :=
    (actual_plane_fixedSet_countable F he
      (strict_opposite_twist_chosen_lift_has_no_boundary_fix F ht) z hu).mono
      (fun q h => (hfix 1 q).mp h)
  obtain ⟨A,hAm,hAf,r,p,hr,hrp,hrq,hα,⟨T⟩⟩ :=
    conjugate_has_exact_radial_translation_arc_and_chart (G 1) m hcount hm
  let g : Plane ≃ₜ Plane := (A.symm.trans (G 1)).trans A
  let α := nativeRadialArc m p (g p)
  have hz : allLoopVariationZero (G 1) :=
    opposite_twist_actual_perturbation_has_all_variations_zero F he hu ht G hG h₀ hfix
  have hzg : allLoopVariationZero g := all_variations_zero_under_native_conjugacy A (G 1) hz
  obtain ⟨U,hU,hU0,hU1⟩ := actual_perturbed_plane_has_identity_path e F he G hG h₀
  let H : I → Plane ≃ₜ Plane := fun t => (A.symm.trans (U t)).trans A
  have hH : Continuous (fun v : I × Plane => H v.1 v.2) :=
    A.continuous.comp (hU.comp (continuous_fst.prodMk (A.symm.continuous.comp continuous_snd)))
  have hH0 (x : Plane) : H 0 x=x := by
    change A (U 0 (A.symm x))=x
    rw [hU0,A.apply_symm_apply]
  have hH1 (x : Plane) : H 1 x=g x := by
    change A (U 1 (A.symm x))=A (G 1 (A.symm x))
    rw [hU1]
  have hsg : Semiconj A (G 1) g := by
    intro q
    change A (G 1 q)=A (G 1 (A.symm (A q)))
    rw [A.symm_apply_apply]
  have hgp : (g : Plane → Plane)^[n] m=m := by
    have h := hsg.iterate_right n m
    rw [hper,hAm] at h
    exact h.symm
  have h2 : g (g p) ≠ p := actual_two_cycle_contradicts_all_variations_zero hα hzg H hH hH0 hH1
  obtain ⟨D₀⟩ := first_contact_from_actual_periodic_point g α hα.2.1 hn hgp
  obtain ⟨B,⟨D⟩⟩ := actual_brown_both_crops_exist hα h2 D₀ T
  obtain ⟨hN,hW⟩ := original_long_brown_curve_has_nonzero_displacement_variation
    hα h2 D T H hH hH0 hH1
  let L := ((trueFirst B).trans (trueMiddle D₀)).trans (trueTerminal B)
  exact hW (hzg L.toContinuousMap (L.source.trans L.target.symm) hN)

#print axioms opposite_twist_actual_perturbation_has_all_variations_zero
#print axioms all_variations_zero_under_native_conjugacy
#print axioms actual_two_cycle_contradicts_all_variations_zero
#print axioms native_poincare_birkhoff_two_distinct_fixed_points
end CannasHarness.Ch05OriginalNativePoincareBirkhoff
