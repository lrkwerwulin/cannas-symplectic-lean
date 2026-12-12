import CannasHarness.Chapter05AngularWindingThroughLadder
import CannasHarness.Chapter05FundamentalRectangleBoundaryTrace
import CannasHarness.Chapter05LiteralStripPlaneExtension

/-! At most one interior fixed point on the original annulus implies
zero displacement winding on every closed loop of every full-plane
lift that avoids fixed points. The proof is by the literal edge
profiles and the punctured-strip deformation, not by index additivity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05OriginalLiftAllLoopWindingZero
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05PeriodicPuncturedStripRetraction Ch05AngularWindingThroughLadder
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing
  Ch05NativeStripDisk Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05ActualBoundaryDisplacementLoop Ch05DeckClassBoundaryNullhomotopy Ch05AnnulusUniqueLiftZero
  Ch05FundamentalRectangleBoundaryTrace Ch05LiteralStripPlaneExtension

private theorem planeAngle_of_positive_scaling (v w : PuncturedPlane) (s : ℝ) (hs : 0 < s)
    (h : v.1 = s • w.1) : planeAngle v = planeAngle w := by
  change turnCircleHomeomorph.symm (unitDirection v) = turnCircleHomeomorph.symm (unitDirection w)
  apply congrArg turnCircleHomeomorph.symm
  apply Circle.ext
  change planeComplex v.1 / ((‖planeComplex v.1‖ : ℝ) : ℂ) =
    planeComplex w.1 / ((‖planeComplex w.1‖ : ℝ) : ℂ)
  rw [h, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs, Complex.real_smul, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hs.ne')

private theorem actual_boundary_angle_constant {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (r : Radius) (hr : ∀ x : ℝ, (F.toFun (x,r)).2 = r)
    (hf : ∀ x : ℝ, displacement F (x,r) ≠ 0) (x y : ℝ) :
    planeAngle ⟨displacement F (x,r), hf x⟩ = planeAngle ⟨displacement F (y,r), hf y⟩ := by
  let D : ℝ → ℝ := fun x => (displacement F (x,r)).1
  have h₀ (x : ℝ) : (displacement F (x,r)).2 = 0 := by
    change ((F.toFun (x,r)).2 : ℝ) - (r : ℝ) = 0
    rw [hr x, sub_self]
  have hfD (x : ℝ) : D x ≠ 0 := fun h => hf x (Prod.ext h (h₀ x))
  have hD : Continuous D := continuous_fst.comp ((continuous_displacement F).comp
    (continuous_id.prodMk continuous_const))
  have hp : 0 < D x / D y := by
    rcases isPreconnected_univ.mapsTo_Ioi_or_Iio hD.continuousOn (fun x _ => hfD x) with (h|h)
    · exact div_pos (h (mem_univ x)) (h (mem_univ y))
    · exact div_pos_of_neg_of_neg (h (mem_univ x)) (h (mem_univ y))
  apply planeAngle_of_positive_scaling _ _ (D x / D y) hp
  apply Prod.ext
  · change D x = D x / D y * D y
    exact (div_mul_cancel₀ _ (hfD y)).symm
  · change (displacement F (x,r)).2 = (D x / D y) * (displacement F (y,r)).2
    rw [h₀, h₀, mul_zero]

theorem actual_lift_fixed_orbit_iff {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) {z : ClosedAnnulus} (hu : ∀ t, e t = t → t = z)
    {c p : ClosedStrip} (hc : F.toFun c = c) :
    F.toFun p = p ↔ ∃ k : ℤ, p = stripDeck k c := by
  constructor
  · intro hp
    exact (annulusCover_eq_iff_deck p c).mp
      ((hu _ (actual_lift_fixed_projects_fixed F hp)).trans
        (hu _ (actual_lift_fixed_projects_fixed F hc)).symm)
  · rintro ⟨k, rfl⟩
    rw [actual_lift_commutes_deck, hc]

theorem literal_plane_displacement_from_clamped_strip {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (x : Plane) :
    planeExtend F.toFun x - x = displacement F (clampedStrip x) := by
  apply Prod.ext
  · rfl
  · change ((F.toFun (clampedStrip x)).2 : ℝ) +
      (x.2 - ((clampedStrip x).2 : ℝ)) - x.2 =
        ((F.toFun (clampedStrip x)).2 : ℝ) - ((clampedStrip x).2 : ℝ)
    ring

def planeLoopAngle (f : Plane → Plane) (hf : Continuous f) (L : C(I, Plane))
    (hn : ∀ t, f (L t) ≠ L t) : C(I, TurnCircle) :=
  planeAngle.comp ⟨fun t => ⟨f (L t) - L t, sub_ne_zero.mpr (hn t)⟩,
    ((hf.comp L.continuous).sub L.continuous).subtype_mk _⟩

/-- This concerns the exact original lift, in every deck class, and its
literal full-plane extension. No Jordan region or disk approximation
is assumed, and the loop may be self-intersecting. -/
theorem original_lift_with_at_most_one_interior_fixed_has_all_loop_winding_zero
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hzi : z ∈ annulusInterior) (hu : ∀ t, e t = t → t = z)
    (L : C(I, Plane)) (hL : L 0 = L 1) (hn : ∀ t, planeExtend F.toFun (L t) ≠ L t) :
    let W := planeLoopAngle (planeExtend F.toFun) (continuous_planeExtend F.continuous_toFun) L hn
    ∃ h : W 0 = W 1, nativeWinding W h = 0 := by
  let W := planeLoopAngle (planeExtend F.toFun) (continuous_planeExtend F.continuous_toFun) L hn
  change ∃ h : W 0 = W 1, nativeWinding W h = 0
  by_cases hex : ∃ p, F.toFun p = p
  · have hfin : {p : ClosedAnnulus | e p = p}.Finite :=
      (Set.finite_singleton z).subset (fun p hp => hu p hp)
    obtain ⟨a, _, ha⟩ := exists_vertical_seam_avoiding_lift_fixes F hfin
    obtain ⟨p, hp⟩ := hex
    obtain ⟨c, hcr, hc, _⟩ := fixed_point_has_representative_in_fundamental_rectangle F a hp
    have hci : c ∈ stripInterior := by
      change annulusCover c ∈ annulusInterior
      rw [hu _ (actual_lift_fixed_projects_fixed F hc)]
      exact hzi
    let b : PeriodicStripGeometry :=
      ⟨a, -1, 1, intoPlane c, fixed_point_in_rectangle_is_angle_interior F ha hcr hc, hci⟩
    have hclamp (q : ClosedStrip) (hq : F.toFun q ≠ q) : intoPlane q ∈ stripDomain b := by
      refine ⟨q.2.2, ?_⟩
      intro k hk
      have heq : q = stripDeck k c := by
        apply Prod.ext
        · exact congrArg (fun x : Plane => x.1) hk
        · apply Subtype.ext
          exact congrArg Prod.snd hk
      exact hq ((actual_lift_fixed_orbit_iff F hu hc).mpr ⟨k, heq⟩)
    let Y : PuncturedStrip b → ClosedStrip := fun q => (q.1.1,⟨q.1.2,q.2.1⟩)
    have hY : Continuous Y := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hD (q : PuncturedStrip b) : displacement F (Y q) ≠ 0 := by
      intro hd
      obtain ⟨k,hk⟩ := (actual_lift_fixed_orbit_iff F hu hc).mp ((displacement_zero_iff F _).mp hd)
      exact q.2.2 k (congrArg intoPlane hk)
    let Φ : C(PuncturedStrip b, TurnCircle) := planeAngle.comp
      ⟨fun q => ⟨displacement F (Y q), hD q⟩, ((continuous_displacement F).comp hY).subtype_mk hD⟩
    have hR (q : PuncturedStrip b) : (q.1.2 + 1) / 2 ∈ I := by
      change (0 : ℝ) ≤ (q.1.2 + 1) / 2 ∧ (q.1.2 + 1) / 2 ≤ 1
      have hq : q.1.2 ∈ Icc (-1 : ℝ) 1 := q.2.1
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    let ρ : C(PuncturedStrip b, I) :=
      ⟨fun q => ⟨(q.1.2 + 1) / 2, hR q⟩,
        (((continuous_snd.comp continuous_subtype_val).add continuous_const).div_const 2).subtype_mk hR⟩
    let P : C(I,TurnCircle) := planeAngle.comp
      ⟨fun t => ⟨displacement F (a,radiusAt t), ha _⟩,
        ((continuous_displacement F).comp (continuous_const.prodMk continuous_radiusAt)).subtype_mk
          (fun t => ha (radiusAt t))⟩
    have hρ (q : PuncturedStrip b) : radiusAt (ρ q) = (Y q).2 := by
      apply Subtype.ext
      change 2 * ((q.1.2 + 1) / 2) - 1 = q.1.2
      ring
    have hbf := original_boundary_free_of_unique_interior_fix hzi hu
    have hbc (r : Radius) (h : ∀ x : AddCircle (1 : ℝ), e (x,r) ≠ (x,r)) (x : ℝ) :
        displacement F (x,r) ≠ 0 :=
      fun hd => h _ (actual_lift_fixed_projects_fixed F ((displacement_zero_iff F _).mp hd))
    have hΦ : ∀ q ∈ ladder b, Φ q = P (ρ q) := by
      intro q hq
      have hg (r : Radius) (hr : (Y q).2 = r) :
          Φ q = planeAngle ⟨displacement F (q.1.1,r), hr ▸ hD q⟩ := by
        apply congrArg planeAngle
        apply Subtype.ext
        exact congrArg (fun u : Radius => displacement F (q.1.1,u)) hr
      have hP (r : Radius) (hr : (Y q).2 = r) :
          P (ρ q) = planeAngle ⟨displacement F (a,r), (hρ q).trans hr ▸ ha (radiusAt (ρ q))⟩ := by
        apply congrArg planeAngle
        apply Subtype.ext
        exact congrArg (fun u : Radius => displacement F (a,u)) ((hρ q).trans hr)
      rcases hq with (hq|hq|⟨k,hq⟩)
      · have hbq : (Y q).2 = bottomRadius := Subtype.ext hq
        rw [hg bottomRadius hbq, hP bottomRadius hbq]
        exact actual_boundary_angle_constant F bottomRadius (actual_lift_preserves_bottom F he)
          (hbc bottomRadius hbf.1) _ _
      · have htq : (Y q).2 = topRadius := Subtype.ext hq
        rw [hg topRadius htq, hP topRadius htq]
        exact actual_boundary_angle_constant F topRadius (actual_lift_preserves_top F he)
          (hbc topRadius hbf.2) _ _
      · apply congrArg planeAngle
        apply Subtype.ext
        change displacement F (Y q) = displacement F (a,radiusAt (ρ q))
        rw [hρ]
        have hh : Y q = stripDeck k (a,(Y q).2) := Prod.ext hq rfl
        exact (congrArg (displacement F) hh).trans (displacement_deck_invariant F k _)
    have hlc (t : I) : F.toFun (clampedStrip (L t)) ≠ clampedStrip (L t) := fun h =>
      hn t ((planeExtend_fix_iff (actual_lift_edgesPreserved F he) (L t)).mpr h)
    let K : C(I,PuncturedStrip b) :=
      ⟨fun t => ⟨intoPlane (clampedStrip (L t)), hclamp _ (hlc t)⟩,
        (continuous_intoPlane.comp (continuous_clampedStrip.comp L.continuous)).subtype_mk _⟩
    have hK : K 0 = K 1 := Subtype.ext (congrArg (intoPlane ∘ clampedStrip) hL)
    have hW : W = Φ.comp K := by
      ext t
      apply congrArg planeAngle
      apply Subtype.ext
      exact literal_plane_displacement_from_clamped_strip F (L t)
    rw [hW]
    exact all_punctured_strip_loops_winding_zero b Φ P ρ hΦ K hK
  · have hf (x : Plane) : planeExtend F.toFun x ≠ x := fun h =>
      hex ⟨clampedStrip x, (planeExtend_fix_iff (actual_lift_edgesPreserved F he) x).mp h⟩
    let Φ : C(Plane,TurnCircle) := planeAngle.comp
      ⟨fun x => ⟨planeExtend F.toFun x - x, sub_ne_zero.mpr (hf x)⟩,
        ((continuous_planeExtend F.continuous_toFun).sub continuous_id).subtype_mk _⟩
    have hW : W = Φ.comp L := by ext t; rfl
    rw [hW]
    exact full_plane_angle_loop_winding_zero Φ L hL

#print axioms actual_lift_fixed_orbit_iff
#print axioms literal_plane_displacement_from_clamped_strip
#print axioms original_lift_with_at_most_one_interior_fixed_has_all_loop_winding_zero
end CannasHarness.Ch05OriginalLiftAllLoopWindingZero
