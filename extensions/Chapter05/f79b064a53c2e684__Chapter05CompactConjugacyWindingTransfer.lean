import CannasHarness.Chapter05PerturbationGlobalWindingTransfer
import CannasHarness.Chapter05PushPlaneHomeomorphismNorth

/-! The actual two-point displacement comparison for every compactly
supported ambient conjugacy, including supports meeting both halves of
the plane. Translating just the support witness gives an identity path
by the already verified lower-half-plane-relative isotopy. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05CompactConjugacyWindingTransfer
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OriginalLiftAllLoopWindingZero Ch05PerturbationGlobalWindingTransfer
  Ch05LiteralStripPlaneExtension Ch05PushPlaneHomeomorphismNorth
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05ActualReturningDisks
  Ch05ActualOpenAnnulusDynamics

private def planeShift (p : Plane) : Plane ≃ₜ Plane where
  toFun q := q + p
  invFun q := q - p
  left_inv q := add_sub_cancel_right q p
  right_inv q := sub_add_cancel q p
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

theorem compact_support_actual_plane_identity_path (A : Plane ≃ₜ Plane) (K : Set Plane)
    (hK : IsCompact K) (hA : ∀ x, x ∉ K → A x = x) :
    ∃ H : I → Plane ≃ₜ Plane,
      Continuous (fun v : I × Plane => H v.1 v.2) ∧
      (∀ x, H 0 x = x) ∧ (∀ x, H 1 x = A x) := by
  obtain ⟨a, ha⟩ := (hK.image (continuous_snd : Continuous (Prod.snd : Plane → ℝ))).bddBelow
  let T := planeShift (0,a)
  let B := (T.trans A).trans T.symm
  have hB (q : Plane) (hq : q.2 ≤ -1) : B q = q := by
    have hj : T q ∉ K := by
      intro hk
      have hge := ha (show (T q).2 ∈ Prod.snd '' K from ⟨T q,hk,rfl⟩)
      change a ≤ q.2 + a at hge
      linarith
    change T.symm (A (T q)) = q
    rw [hA _ hj, T.symm_apply_apply]
  obtain ⟨U,hU,hU0,hU1⟩ := lower_halfPlane_identity_has_isotopy B hB
  let H : I → Plane ≃ₜ Plane := fun t => (T.symm.trans (U t)).trans T
  refine ⟨H, T.continuous.comp (hU.comp (continuous_fst.prodMk (T.symm.continuous.comp continuous_snd))), ?_, ?_⟩
  · intro q
    change T (U 0 (T.symm q)) = q
    rw [hU0, T.apply_symm_apply]
  · intro q
    change T (U 1 (T.symm q)) = A q
    rw [hU1]
    change T (T.symm (A (T (T.symm q)))) = A q
    rw [T.apply_symm_apply, T.apply_symm_apply]

theorem compact_conjugacy_planeLoop_angle_variation
    (A g : Plane ≃ₜ Plane) (K : Set Plane) (hK : IsCompact K)
    (hA : ∀ x, x ∉ K → A x = x)
    (L : C(I,Plane)) (hL : L 0 = L 1) (hN : ∀ s, g (L s) ≠ L s) :
    let f := (A.symm.trans g).trans A
    let Q : C(I,Plane) := ⟨fun s => A (L s), A.continuous.comp L.continuous⟩
    ∀ (hQ : ∀ s, f (Q s) ≠ Q s),
      angularVariation (planeLoopAngle f f.continuous Q hQ) =
      angularVariation (planeLoopAngle g g.continuous L hN) := by
  let f := (A.symm.trans g).trans A
  let Q : C(I,Plane) := ⟨fun s => A (L s), A.continuous.comp L.continuous⟩
  change ∀ (hQ : ∀ t, f (Q t) ≠ Q t),
    angularVariation (planeLoopAngle f f.continuous Q hQ) =
    angularVariation (planeLoopAngle g g.continuous L hN)
  intro hQ
  obtain ⟨H,hH,hH0,hH1⟩ := compact_support_actual_plane_identity_path A K hK hA
  let C : C(I × I, TurnCircle) := planeAngle.comp
    ⟨fun v => ⟨H v.1 (g (L v.2)) - H v.1 (L v.2),
      sub_ne_zero.mpr (fun he => hN v.2 ((H v.1).injective he))⟩,
      ((hH.comp (continuous_fst.prodMk (g.continuous.comp (L.continuous.comp continuous_snd)))).sub
        (hH.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)))).subtype_mk _⟩
  have hC (t : I) : C (t,0) = C (t,1) := by
    apply congrArg planeAngle; apply Subtype.ext
    change H t (g (L 0)) - H t (L 0) = H t (g (L 1)) - H t (L 1)
    rw [hL]
  have h0 : angularSlice C 0 = planeLoopAngle g g.continuous L hN := by
    ext t
    apply congrArg planeAngle; apply Subtype.ext
    change H 0 (g (L t)) - H 0 (L t) = g (L t) - L t
    rw [hH0, hH0]
  have h1 : angularSlice C 1 = planeLoopAngle f f.continuous Q hQ := by
    ext t
    apply congrArg planeAngle; apply Subtype.ext
    change H 1 (g (L t)) - H 1 (L t) = A (g (A.symm (A (L t)))) - A (L t)
    rw [hH1, hH1, A.symm_apply_apply]
  have he := angularVariation_family_constant_difference C
    (fun t => by rw [hC t, hC 0, sub_self, sub_self]) 1 0
  rwa [h0,h1] at he

/-- The all-loop obstruction survives the actual original plane family
and any genuine compactly supported conjugacy. The statement does not
supply a nonzero Jordan index or assert one exists. -/
theorem compactly_conjugated_actual_perturbation_all_loop_winding_zero
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hzi : z ∈ annulusInterior) (hu : ∀ t, e t = t → t = z)
    (G : ℝ → Plane ≃ₜ Plane)
    (hG : Continuous (fun v : ℝ × Plane => G v.1 v.2))
    (h₀ : ∀ y, G 0 y = planeExtend F.toFun y)
    (hfix : ∀ t y, G t y = y ↔ planeExtend F.toFun y = y)
    (A : Plane ≃ₜ Plane) (K : Set Plane) (hK : IsCompact K)
    (hA : ∀ x, x ∉ K → A x = x) :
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
  have hv := compact_conjugacy_planeLoop_angle_variation A (G 1) K hK hA L hL hN hQ'
  have hz := nativeWinding_cast _ hc
  rw [hZ, Int.cast_zero, ← hv] at hz
  let W := planeLoopAngle f f.continuous Q hQ
  have hE : planeLoopAngle f f.continuous Q' hQ' = W := by
    ext t
    apply congrArg planeAngle; apply Subtype.ext
    change f (Q' t) - Q' t = f (Q t) - Q t
    rw [hEQ]
  rw [hE] at hz
  have hw : W 0 = W 1 := by
    apply congrArg planeAngle; apply Subtype.ext
    change f (Q 0) - Q 0 = f (Q 1) - Q 1
    rw [hQclose]
  change ∃ h : W 0 = W 1, nativeWinding W h = 0
  refine ⟨hw, ?_⟩
  have hzr : (nativeWinding W hw : ℝ) = 0 := (nativeWinding_cast _ _).trans hz.symm
  exact_mod_cast hzr

#print axioms compact_support_actual_plane_identity_path
#print axioms compact_conjugacy_planeLoop_angle_variation
#print axioms compactly_conjugated_actual_perturbation_all_loop_winding_zero
end CannasHarness.Ch05CompactConjugacyWindingTransfer
