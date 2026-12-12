import CannasHarness.Chapter05OriginalLiftAllLoopWindingZero

/-! The all-loop obstruction does not need to assume a unique base
fixed point is interior. It suffices that the actual lift fixes
neither boundary. If it has a fixed point it projects to an interior
one; if it has none the entire plane contraction applies directly.
For the original opposite twist, its strict horizontal signs give the
required chosen-lift boundary condition, regardless of base rotations. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05OriginalBoundaryAwareZeroWinding
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OriginalLiftAllLoopWindingZero Ch05AngularWindingThroughLadder
  Ch05LiteralStripPlaneExtension
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics Ch05AnnulusUniqueLiftZero

def StrictOppositeTwistOnActualEdges {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) : Prop :=
  ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
    (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
  ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
    (∀ x, (F.toFun (x, topRadius)).1 < x))

theorem strict_opposite_twist_chosen_lift_has_no_boundary_fix
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (ht : StrictOppositeTwistOnActualEdges F) (p : ClosedStrip)
    (hp : p.2 = bottomRadius ∨ p.2 = topRadius) : F.toFun p ≠ p := by
  intro hf
  rcases p with ⟨x,r⟩
  have hx := congrArg (fun q : ClosedStrip => q.1) hf
  rcases hp with (h|h)
  · change r = bottomRadius at h
    subst r
    exact ht.elim (fun h => (h.1 x).ne hx) (fun h => (h.1 x).ne' hx)
  · change r = topRadius at h
    subst r
    exact ht.elim (fun h => (h.2 x).ne' hx) (fun h => (h.2 x).ne hx)

theorem globally_fixedFree_plane_has_zero_loop_winding
    (f : Plane → Plane) (hf : Continuous f) (hn : ∀ p, f p ≠ p)
    (L : C(I,Plane)) (hL : L 0 = L 1) :
    let W := planeLoopAngle f hf L (fun s => hn (L s))
    ∃ h : W 0 = W 1, nativeWinding W h = 0 := by
  let Φ : C(Plane,TurnCircle) := planeAngle.comp
    ⟨fun x => ⟨f x - x, sub_ne_zero.mpr (hn x)⟩, (hf.sub continuous_id).subtype_mk _⟩
  exact full_plane_angle_loop_winding_zero Φ L hL

theorem original_lift_all_winding_zero_under_arbitrary_singleton
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hu : ∀ x, e x = x → x = z)
    (hb : ∀ p : ClosedStrip, p.2 = bottomRadius ∨ p.2 = topRadius → F.toFun p ≠ p)
    (L : C(I,Plane)) (hL : L 0 = L 1) (hn : ∀ s, planeExtend F.toFun (L s) ≠ L s) :
    let W := planeLoopAngle (planeExtend F.toFun) (continuous_planeExtend F.continuous_toFun) L hn
    ∃ h : W 0 = W 1, nativeWinding W h = 0 := by
  classical
  by_cases hF : ∃ p, F.toFun p = p
  · obtain ⟨p,hp⟩ := hF
    have hz := hu (annulusCover p) (actual_lift_fixed_projects_fixed F hp)
    have hu' (x : ClosedAnnulus) (hx : e x = x) : x = annulusCover p :=
      (hu x hx).trans hz.symm
    have hlo : (p.2 : ℝ) ≠ -1 := fun h => hb p (Or.inl (Subtype.ext h)) hp
    have hhi : (p.2 : ℝ) ≠ 1 := fun h => hb p (Or.inr (Subtype.ext h)) hp
    have hz' : annulusCover p ∈ annulusInterior := by
      change (-1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1
      exact ⟨lt_of_le_of_ne p.2.2.1 hlo.symm, lt_of_le_of_ne p.2.2.2 hhi⟩
    exact original_lift_with_at_most_one_interior_fixed_has_all_loop_winding_zero F he hz' hu' L hL hn
  · have hp (x : Plane) : planeExtend F.toFun x ≠ x := fun hm =>
      hF ⟨clampedStrip x, (planeExtend_fix_iff (actual_lift_edgesPreserved F he) x).mp hm⟩
    exact globally_fixedFree_plane_has_zero_loop_winding _ (continuous_planeExtend F.continuous_toFun) hp L hL

theorem original_opposite_twist_all_loop_winding_zero_at_most_one
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hu : ∀ x, e x = x → x = z) (ht : StrictOppositeTwistOnActualEdges F)
    (L : C(I,Plane)) (hL : L 0 = L 1) (hn : ∀ s, planeExtend F.toFun (L s) ≠ L s) :
    let W := planeLoopAngle (planeExtend F.toFun) (continuous_planeExtend F.continuous_toFun) L hn
    ∃ h : W 0 = W 1, nativeWinding W h = 0 :=
  original_lift_all_winding_zero_under_arbitrary_singleton F he hu
    (strict_opposite_twist_chosen_lift_has_no_boundary_fix F ht) L hL hn

#print axioms strict_opposite_twist_chosen_lift_has_no_boundary_fix
#print axioms original_lift_all_winding_zero_under_arbitrary_singleton
#print axioms original_opposite_twist_all_loop_winding_zero_at_most_one
end CannasHarness.Ch05OriginalBoundaryAwareZeroWinding
