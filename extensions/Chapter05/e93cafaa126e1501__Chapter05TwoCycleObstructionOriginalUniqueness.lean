import CannasHarness.Chapter05ArbitraryConjugacyZeroWinding
import CannasHarness.Chapter05TwoCycleDisplacementWinding
import CannasHarness.Chapter05ActualPlaneLiftIsotopy

/-! In the actual original at-most-one setting, the real perturbation
and any ambient conjugacy have zero displacement winding on all
fixed-point-free loops. The exact two-cycle Jordan loop computed
independently has odd winding, so that return branch is excluded.
The longer earliest-return branch is not excluded here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05TwoCycleObstructionOriginalUniqueness
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OriginalLiftAllLoopWindingZero Ch05PerturbationGlobalWindingTransfer
  Ch05ArbitraryConjugacyZeroWinding Ch05TwoCycleDisplacementWinding
  Ch05LiteralStripPlaneExtension Ch05ActualPlaneLiftIsotopy Ch05NativeTranslationArcAtPeriodicPoint
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics

theorem any_conjugate_actual_perturbation_all_loop_winding_zero
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hzi : z ∈ annulusInterior) (hu : ∀ t, e t = t → t = z)
    (G : ℝ → Plane ≃ₜ Plane)
    (hG : Continuous (fun v : ℝ × Plane => G v.1 v.2))
    (h₀ : ∀ y, G 0 y = planeExtend F.toFun y)
    (hfix : ∀ t y, G t y = y ↔ planeExtend F.toFun y = y)
    (A : Plane ≃ₜ Plane) :
    let f := (A.symm.trans (G 1)).trans A
    ∀ (Q : C(I,Plane)), Q 0 = Q 1 → ∀ (hQ : ∀ t, f (Q t) ≠ Q t),
      let W := planeLoopAngle f f.continuous Q hQ
      ∃ h : W 0 = W 1, nativeWinding W h = 0 := by
  let f := (A.symm.trans (G 1)).trans A
  change ∀ (Q : C(I,Plane)), Q 0 = Q 1 → ∀ (hQ : ∀ t, f (Q t) ≠ Q t),
    let W := planeLoopAngle f f.continuous Q hQ
    ∃ h : W 0 = W 1, nativeWinding W h = 0
  intro Q hQclose hQ
  let L : C(I,Plane) := ⟨fun t => A.symm (Q t), A.symm.continuous.comp Q.continuous⟩
  have hL : L 0 = L 1 := congrArg A.symm hQclose
  have hN (t : I) : G 1 (L t) ≠ L t := by
    intro h
    apply hQ t
    change A (G 1 (L t)) = Q t
    rw [h]
    exact A.apply_symm_apply (Q t)
  let Q' : C(I,Plane) := ⟨fun t => A (L t), A.continuous.comp L.continuous⟩
  have hEQ : Q' = Q := by
    apply DFunLike.ext
    intro t
    exact A.apply_symm_apply (Q t)
  have hQ' (t : I) : f (Q' t) ≠ Q' t := by rw [hEQ]; exact hQ t
  obtain ⟨hc,hZ⟩ := perturbed_plane_of_lift_all_loop_winding_zero F he hzi hu G hG h₀ hfix L hL hN
  have hz := nativeWinding_cast _ hc
  rw [hZ, Int.cast_zero] at hz
  have hv := planeLoop_zero_under_arbitrary_conjugacy A (G 1) L hL hN hz.symm hQ'
  let W := planeLoopAngle f f.continuous Q hQ
  have hE : planeLoopAngle f f.continuous Q' hQ' = W := by
    ext t
    apply congrArg planeAngle; apply Subtype.ext
    change f (Q' t) - Q' t = f (Q t) - Q t
    rw [hEQ]
  rw [hE] at hv
  have hw : W 0 = W 1 := by
    apply congrArg planeAngle; apply Subtype.ext
    change f (Q 0) - Q 0 = f (Q 1) - Q 1
    rw [hQclose]
  change ∃ h : W 0 = W 1, nativeWinding W h = 0
  refine ⟨hw, ?_⟩
  have hzr : (nativeWinding W hw : ℝ) = 0 := (nativeWinding_cast _ _).trans hv
  exact_mod_cast hzr

/-- The genuinely nondegenerate two-cycle branch is impossible for the
actual original lift perturbation if the original annulus has at most
one fixed point, necessarily in its interior. No assertion is made
about the remaining first-return branches. -/
theorem original_unique_fixed_rules_out_two_cycle_translation_arc_return
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hzi : z ∈ annulusInterior) (hu : ∀ q, e q = q → q = z)
    (G : ℝ → Plane ≃ₜ Plane)
    (hG : Continuous (fun v : ℝ × Plane => G v.1 v.2))
    (h₀ : ∀ y, G 0 y = planeExtend F.toFun y)
    (hfix : ∀ t y, G t y = y ↔ planeExtend F.toFun y = y)
    (A : Plane ≃ₜ Plane) {m p : Plane}
    {α : Path p (((A.symm.trans (G 1)).trans A) p)}
    (ha : TranslationArcAt m p α) :
    ((A.symm.trans (G 1)).trans A) (((A.symm.trans (G 1)).trans A) p) ≠ p := by
  let f : Plane ≃ₜ Plane := (A.symm.trans (G 1)).trans A
  intro h2
  obtain ⟨H,hH,hH0,hH1⟩ := actual_perturbed_plane_has_identity_path e F he G hG h₀
  let K : I → Plane ≃ₜ Plane := fun t => (A.symm.trans (H t)).trans A
  have hK : Continuous (fun v : I × Plane => K v.1 v.2) :=
    A.continuous.comp (hH.comp (continuous_fst.prodMk (A.symm.continuous.comp continuous_snd)))
  have hK0 (x : Plane) : K 0 x = x := by
    change A (H 0 (A.symm x)) = x
    rw [hH0, A.apply_symm_apply]
  have hK1 (x : Plane) : K 1 x = f x := by
    change A (H 1 (A.symm x)) = A (G 1 (A.symm x))
    rw [hH1]
  obtain ⟨hL, hc, k, hodd⟩ :=
    actual_two_cycle_jordan_displacement_has_odd_winding ha h2 K hK hK0 hK1
  let B : Path (f p) p := (α.map f.continuous).cast rfl h2.symm
  let L : Path p p := α.trans B
  let Q : C(I,Plane) := L.toContinuousMap
  have hQ : Q 0 = Q 1 := L.source.trans L.target.symm
  obtain ⟨hZ, hZeq⟩ :=
    any_conjugate_actual_perturbation_all_loop_winding_zero F he hzi hu G hG h₀ hfix A Q hQ hL
  have hW : planeLoopAngle f f.continuous Q hL = displacementAngleAlong f L hL := by
    ext s; rfl
  have hz := nativeWinding_cast _ hZ
  rw [hZeq, Int.cast_zero, hW] at hz
  have hreal : ((2 * k + 1 : ℤ) : ℝ) = 0 := by
    rw [← hodd]
    exact (nativeWinding_cast _ hc).trans hz.symm
  have hi : 2 * k + 1 = 0 := by exact_mod_cast hreal
  omega

#print axioms any_conjugate_actual_perturbation_all_loop_winding_zero
#print axioms original_unique_fixed_rules_out_two_cycle_translation_arc_return
end CannasHarness.Ch05TwoCycleObstructionOriginalUniqueness
