import CannasHarness.Chapter05PushPlaneHomeomorphismNorth
import CannasHarness.Chapter05OriginalPerturbedPlaneDynamics

/-! The actual plane extension is isotopic to the identity through real
homeomorphisms. Its lower real boundary action is increasing by
injectivity, continuity and positive unit deck direction. Interpolating
that real action and pushing the remaining lower-half-plane-relative
map supplies the explicit planar orientation witness. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05ActualPlaneLiftIsotopy
open Set Function MeasureTheory Topology unitInterval
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05ActualReturningDisks
  Ch05ActualOpenAnnulusDynamics Ch05NativeStripDisk Ch05ActualPeriodicFreeDiskChain
  Ch05LiteralStripPlaneExtension Ch05PushPlaneHomeomorphismNorth Ch05OriginalPerturbedPlaneDynamics

def lowerEdgeAction {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) (x : ℝ) : ℝ :=
  (F.toFun (x, bottomRadius)).1

private theorem continuous_lowerEdgeAction {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) :
    Continuous (lowerEdgeAction F) :=
  continuous_fst.comp (F.continuous_toFun.comp (continuous_id.prodMk continuous_const))

private theorem lowerEdgeAction_injective (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) : Injective (lowerEdgeAction F) := by
  intro x y h
  have hF : F.toFun (x, bottomRadius) = F.toFun (y, bottomRadius) :=
    Prod.ext h ((actual_lift_preserves_bottom F he x).trans (actual_lift_preserves_bottom F he y).symm)
  exact congrArg Prod.fst ((actualLiftHomeomorph e F).injective hF)

private theorem lowerEdgeAction_strictMono (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) : StrictMono (lowerEdgeAction F) := by
  intro x y hxy
  by_contra h
  have hyx : lowerEdgeAction F y ≤ lowerEdgeAction F x := le_of_not_gt h
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (y - x))
  have hky : y ≤ x + (k : ℝ) := by
    linarith [(le_max_right 0 (y - x)).trans_lt hk]
  have hk0 : (0 : ℝ) < k := (le_max_left 0 (y - x)).trans_lt hk
  have hdeck : lowerEdgeAction F (x + (k : ℝ)) = lowerEdgeAction F x + (k : ℝ) := by
    have hD := congrArg (fun p : ClosedStrip => p.1) (actual_lift_commutes_deck F (k : ℤ) (x, bottomRadius))
    simpa only [stripDeck_apply, Int.cast_natCast, lowerEdgeAction] using hD
  have hmem : lowerEdgeAction F x ∈ Icc (lowerEdgeAction F y) (lowerEdgeAction F (x + k)) :=
    ⟨hyx, hdeck.symm ▸ le_add_of_nonneg_right hk0.le⟩
  obtain ⟨z, hz, hzx⟩ := intermediate_value_Icc hky (continuous_lowerEdgeAction F).continuousOn hmem
  have heq := lowerEdgeAction_injective e F he hzx
  exact (not_le_of_gt hxy) (heq ▸ hz.1)

private theorem lowerEdgeAction_surjective (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) : Surjective (lowerEdgeAction F) := by
  intro x
  obtain ⟨p, hp⟩ := (actualLiftHomeomorph e F).surjective (x, bottomRadius)
  have hr : p.2 = bottomRadius := ((actual_lift_edgesPreserved F he).1 p).mp
    (congrArg (fun q : ClosedStrip => q.2) hp)
  refine ⟨p.1, ?_⟩
  unfold lowerEdgeAction
  rw [show ((p.1, bottomRadius) : ClosedStrip) = p from Prod.ext rfl hr.symm]
  exact congrArg (fun q : ClosedStrip => q.1) hp

private def linearBlend (b : ℝ → ℝ) (t : I) (x : ℝ) : ℝ := (1 - (t : ℝ)) * x + (t : ℝ) * b x

private theorem continuous_linearBlend (b : ℝ → ℝ) (hb : Continuous b) :
    Continuous (fun v : I × ℝ => linearBlend b v.1 v.2) := by
  have hc : Continuous (fun v : I × ℝ => (v.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub hc).mul continuous_snd).add (hc.mul (hb.comp continuous_snd))

private theorem blend_strictMono (b : ℝ → ℝ) (hb : StrictMono b) (t : I) :
    StrictMono (linearBlend b t) := by
  intro x y h
  by_cases ht : (t : ℝ) = 0
  · simpa only [linearBlend, ht, sub_zero, one_mul, zero_mul, add_zero] using h
  · have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr t.2.2))
      (mul_lt_mul_of_pos_left (hb h) ht0)

private theorem blend_surjective (b : ℝ → ℝ) (hb : StrictMono b) (hc : Continuous b)
    (hs : Surjective b) (t : I) : Surjective (linearBlend b t) := by
  intro y
  obtain ⟨u, hu⟩ := hs y
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h1 : linearBlend b t (min y u) ≤ y := by
    calc
      _ ≤ (1 - (t : ℝ)) * y + (t : ℝ) * y :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht1)
          (mul_le_mul_of_nonneg_left ((hb.monotone (min_le_right _ _)).trans (le_of_eq hu)) ht0)
      _ = y := by ring
  have h2 : y ≤ linearBlend b t (max y u) := by
    calc
      y = (1 - (t : ℝ)) * y + (t : ℝ) * y := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
        (mul_le_mul_of_nonneg_left ((le_of_eq hu.symm).trans (hb.monotone (le_max_right _ _))) ht0)
  have ht := (continuous_linearBlend b hc).comp
    (show Continuous (fun x : ℝ => ((t, x) : I × ℝ)) from continuous_const.prodMk continuous_id)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (le_trans (min_le_left y u) (le_max_left y u))
    ht.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx⟩

private def blendHomeomorph (b : ℝ → ℝ) (hb : StrictMono b) (hc : Continuous b)
    (hs : Surjective b) (t : I) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (linearBlend b t) (blend_strictMono b hb t)
    (blend_surjective b hb hc hs t)).toHomeomorph

/-- The actual same plane lift has native identity-to-lift isotopy. -/
theorem actual_plane_lift_identity_isotopy (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) :
    ∃ H : I → Plane ≃ₜ Plane, (Continuous (fun v : I × Plane => H v.1 v.2)) ∧
      (∀ p, H 0 p = p) ∧ (∀ p, H 1 p = planeExtend F.toFun p) := by
  let b := lowerEdgeAction F
  have hb := lowerEdgeAction_strictMono e F he
  have hc := continuous_lowerEdgeAction F
  have hs := lowerEdgeAction_surjective e F he
  let B : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective b hb hs).toHomeomorph
  let W : Plane ≃ₜ Plane := B.prodCongr (Homeomorph.refl ℝ)
  let E : Plane ≃ₜ Plane := planeExtendHomeomorph (actualLiftHomeomorph e F) (actual_lift_edgesPreserved F he)
  let M : Plane ≃ₜ Plane := E.trans W.symm
  have hE_lower (p : Plane) (hp : p.2 ≤ -1) : E p = W p := by
    have hcl : clampedStrip p = (p.1, bottomRadius) :=
      Prod.ext rfl (projIcc_of_le_left (by norm_num : (-1 : ℝ) ≤ 1) hp)
    change planeExtend F.toFun p = (b p.1, p.2)
    unfold planeExtend verticalExcess
    rw [hcl]
    change ((F.toFun (p.1, bottomRadius)).1,
      ((F.toFun (p.1, bottomRadius)).2 : ℝ) + (p.2 - (bottomRadius : ℝ))) = (b p.1, p.2)
    rw [actual_lift_preserves_bottom F he]
    apply Prod.ext
    · rfl
    · change (bottomRadius : ℝ) + (p.2 - (bottomRadius : ℝ)) = p.2
      ring
  have hM : ∀ p : Plane, p.2 ≤ (-1 : ℝ) → M p = p := by
    intro p hp
    change W.symm (E p) = p
    rw [hE_lower p hp, W.symm_apply_apply]
  obtain ⟨G, hG, hG0, hG1⟩ := lower_halfPlane_identity_has_isotopy M hM
  let J : I → Plane ≃ₜ Plane := fun t =>
    (blendHomeomorph b hb hc hs t).prodCongr (Homeomorph.refl ℝ)
  have hJ : Continuous (fun v : I × Plane => J v.1 v.2) :=
    ((continuous_linearBlend b hc).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
  refine ⟨fun t => (G t).trans (J t), hJ.comp (continuous_fst.prodMk hG), ?_, ?_⟩
  · intro p
    change J 0 (G 0 p) = p
    rw [hG0]
    change (linearBlend b 0 p.1, p.2) = p
    simp [linearBlend]
  · intro p
    change J 1 (G 1 p) = E p
    rw [hG1]
    have hj (q : Plane) : J 1 q = W q := by
      change (linearBlend b 1 q.1, q.2) = (b q.1, q.2)
      simp [linearBlend]
    rw [hj]
    exact W.apply_symm_apply (E p)

/-- The actual full plane orbit perturbation can be reached by a path of
homeomorphisms from identity as well. This verifies the required
orientation witness directly, without importing an orientation theorem. -/
theorem actual_perturbed_plane_has_identity_path (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (G : ℝ → Plane ≃ₜ Plane)
    (hG : Continuous (fun v : ℝ × Plane => G v.1 v.2))
    (h0 : ∀ p, G 0 p = planeExtend F.toFun p) :
    ∃ H : I → Plane ≃ₜ Plane, (Continuous (fun v : I × Plane => H v.1 v.2)) ∧
      (∀ p, H 0 p = p) ∧ (∀ p, H 1 p = G 1 p) := by
  let E : Plane ≃ₜ Plane := planeExtendHomeomorph (actualLiftHomeomorph e F) (actual_lift_edgesPreserved F he)
  obtain ⟨J, hJ, hJ0, hJ1⟩ := actual_plane_lift_identity_isotopy e F he
  let H : I → Plane ≃ₜ Plane := fun t => ((J t).trans E.symm).trans (G t)
  refine ⟨H, hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk (E.symm.continuous.comp hJ)),
    ?_, ?_⟩
  · intro p
    change G 0 (E.symm (J 0 p)) = p
    rw [hJ0, h0]
    exact E.apply_symm_apply p
  · intro p
    change G 1 (E.symm (J 1 p)) = G 1 p
    rw [hJ1]
    exact congrArg (G 1) (E.symm_apply_apply p)

#print axioms actual_plane_lift_identity_isotopy
#print axioms actual_perturbed_plane_has_identity_path
end CannasHarness.Ch05ActualPlaneLiftIsotopy
