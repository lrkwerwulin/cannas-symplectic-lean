import CannasHarness.Chapter05PeriodicPuncturedStripRetraction

/-! A closed loop has winding zero if its angles factor through an
ordinary interval. Retraction to the actual closed-cell ladder reduces
every loop in the punctured strip to this case when the angle on the
ladder depends only on height. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05AngularWindingThroughLadder
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05PeriodicPuncturedStripRetraction

theorem angularVariation_factors_closed_through_interval
    (P : C(I, TurnCircle)) (β : C(I, I)) (hβ : β 0 = β 1) :
    angularVariation (P.comp β) = 0 := by
  let R := relativePathAngle P
  let L : C(I, ℝ) := ⟨fun t => R (β t) - R (β 0),
    (R.continuous.comp β.continuous).sub continuous_const⟩
  have h0 : L 0 = 0 := by
    change R (β 0) - R (β 0) = 0
    exact sub_self _
  have h1 (t : I) : ((L t : ℝ) : TurnCircle) = (P.comp β) t - (P.comp β) 0 := by
    change ((R (β t) - R (β 0) : ℝ) : TurnCircle) = P (β t) - P (β 0)
    rw [show R (β t) - R (β 0) = R (β t) + -R (β 0) from sub_eq_add_neg _ _,
      AddCircle.coe_add, AddCircle.coe_neg, relativePathAngle_projects, relativePathAngle_projects]
    abel
  have he := relativePathAngle_unique (P.comp β) L h0 h1
  change relativePathAngle (P.comp β) 1 = 0
  rw [← he]
  change R (β 1) - R (β 0) = 0
  rw [hβ, sub_self]

/-- A full result for all loops, not just loops with a prescribed
number of seams or convex position. -/
theorem all_punctured_strip_loops_winding_zero
    (b : PeriodicStripGeometry) (Φ : C(PuncturedStrip b, TurnCircle))
    (P : C(I, TurnCircle)) (ρ : C(PuncturedStrip b, I))
    (hΦ : ∀ p ∈ ladder b, Φ p = P (ρ p))
    (L : C(I, PuncturedStrip b)) (hL : L 0 = L 1) :
    ∃ h : (Φ.comp L) 0 = (Φ.comp L) 1, nativeWinding (Φ.comp L) h = 0 := by
  let H : C(I × I, PuncturedStrip b) :=
    ⟨fun v => stripDeformation b (v.1,L v.2),
      (continuous_stripDeformation b).comp (continuous_fst.prodMk (L.continuous.comp continuous_snd))⟩
  let C := Φ.comp H
  have hC (t : I) : C (t,0) = C (t,1) := by
    change Φ (stripDeformation b (t,L 0)) = Φ (stripDeformation b (t,L 1))
    rw [hL]
  have h0 : angularSlice C 0 = Φ.comp L := by
    ext t
    exact congrArg Φ (stripDeformation_zero b (L t))
  let β := ρ.comp (angularSlice H 1)
  have hβ : β 0 = β 1 := by
    change ρ (stripDeformation b (1,L 0)) = ρ (stripDeformation b (1,L 1))
    rw [hL]
  have h1 : angularSlice C 1 = P.comp β := by
    ext t
    exact hΦ (stripDeformation b (1,L t)) (stripDeformation_one_on_ladder b (L t))
  have hh := angularVariation_family_constant_difference C
    (fun t => by rw [hC t, hC 0, sub_self, sub_self]) 0 1
  rw [h0, h1, angularVariation_factors_closed_through_interval P β hβ] at hh
  have hc : (Φ.comp L) 0 = (Φ.comp L) 1 := congrArg Φ hL
  refine ⟨hc, ?_⟩
  have hw : (nativeWinding (Φ.comp L) hc : ℝ) = 0 := (nativeWinding_cast _ _).trans hh
  exact_mod_cast hw

/-- A circle-valued map on the full real plane gives winding zero for
the image of every spatial loop, by an explicit affine contraction. -/
theorem full_plane_angle_loop_winding_zero (Φ : C(VectorPlane, TurnCircle))
    (L : C(I, VectorPlane)) (hL : L 0 = L 1) :
    ∃ h : (Φ.comp L) 0 = (Φ.comp L) 1, nativeWinding (Φ.comp L) h = 0 := by
  let V : I × I → VectorPlane := fun v =>
    (1 - (v.1 : ℝ)) • L v.2 + (v.1 : ℝ) • L 0
  have ht : Continuous (fun v : I × I => (v.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  let C : C(I × I, TurnCircle) := Φ.comp ⟨V, ((continuous_const.sub ht).smul
    (L.continuous.comp continuous_snd)).add (ht.smul continuous_const)⟩
  have hC (t : I) : C (t,0) = C (t,1) := by
    change Φ (V (t,0)) = Φ (V (t,1))
    simp only [V, hL]
  have h0 : angularSlice C 0 = Φ.comp L := by
    ext t
    change Φ ((1 - (0 : ℝ)) • L t + (0 : ℝ) • L 0) = Φ (L t)
    simp
  have h1 : angularSlice C 1 = .const I (Φ (L 0)) := by
    ext t
    change Φ ((1 - (1 : ℝ)) • L t + (1 : ℝ) • L 0) = Φ (L 0)
    simp
  have hv := angularVariation_family_constant_difference C
    (fun t => by rw [hC t, hC 0, sub_self, sub_self]) 0 1
  rw [h0, h1, angularVariation_const] at hv
  refine ⟨congrArg Φ hL, ?_⟩
  have hz : (nativeWinding (Φ.comp L) (congrArg Φ hL) : ℝ) = 0 := (nativeWinding_cast _ _).trans hv
  exact_mod_cast hz

#print axioms angularVariation_factors_closed_through_interval
#print axioms all_punctured_strip_loops_winding_zero
#print axioms full_plane_angle_loop_winding_zero
end CannasHarness.Ch05AngularWindingThroughLadder
