import CannasHarness.Chapter05DeckClassBoundaryNullhomotopy

/-! An actual unique interior fixed point of the base map gives exactly one
zero of the appropriate lifted displacement in a fundamental rectangle.
The seam is genuinely chosen away from the projected fixed set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology
namespace CannasHarness.Ch05AnnulusUniqueLiftZero
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05PuncturedPlanePathCancellation Ch05ActualBoundaryDisplacementLoop
  Ch05DeckClassBoundaryNullhomotopy

def fundamentalRectangle (a : ℝ) : Set ClosedStrip :=
  {p | p.1 ∈ Icc a (a + 1)}

theorem actual_lift_fixed_projects_fixed {e : ClosedAnnulus → ClosedAnnulus}
    (G : ActualLift e) {p : ClosedStrip} (hp : G.toFun p = p) :
    e (annulusCover p) = annulusCover p :=
  (G.projects p).symm.trans (congrArg annulusCover hp)

theorem vertical_right_seam_avoids_zero {e : ClosedAnnulus → ClosedAnnulus}
    (G : ActualLift e) (a : ℝ) (hs : ∀ r : Radius, displacement G (a, r) ≠ 0)
    (r : Radius) : displacement G (a + 1, r) ≠ 0 := by
  intro hz
  have h := displacement_deck_invariant G 1 (a, r)
  have h' : displacement G (a + 1, r) = displacement G (a, r) := by
    simpa using h
  exact hs r (h'.symm.trans hz)

theorem fixed_point_in_rectangle_is_angle_interior {e : ClosedAnnulus → ClosedAnnulus}
    (G : ActualLift e) {a : ℝ} (hs : ∀ r : Radius, displacement G (a, r) ≠ 0)
    {p : ClosedStrip} (hp : p ∈ fundamentalRectangle a) (hf : G.toFun p = p) :
    p.1 ∈ Ioo a (a + 1) := by
  have hzero := (displacement_zero_iff G p).mpr hf
  have hbounds : p.1 ∈ Icc a (a + 1) := hp
  have hl : p.1 ≠ a := by
    intro hx
    have heq : p = (a, p.2) := Prod.ext hx rfl
    exact hs p.2 (heq ▸ hzero)
  have hr : p.1 ≠ a + 1 := by
    intro hx
    have heq : p = (a + 1, p.2) := Prod.ext hx rfl
    exact vertical_right_seam_avoids_zero G a hs p.2 (heq ▸ hzero)
  exact ⟨lt_of_le_of_ne hbounds.1 hl.symm, lt_of_le_of_ne hbounds.2 hr⟩

theorem annulusCover_injOn_fundamental_halfopen (a : ℝ) :
    InjOn annulusCover {p : ClosedStrip | p.1 ∈ Ico a (a + 1)} := by
  intro p hp q hq heq
  have h₁ : (p.1 : AddCircle (1 : ℝ)) = (q.1 : AddCircle (1 : ℝ)) :=
    congrArg (fun z : ClosedAnnulus => z.1) heq
  exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hp hq).mp h₁)
    (congrArg (fun z : ClosedAnnulus => z.2) heq)

theorem fixed_point_has_representative_in_fundamental_rectangle
    {e : ClosedAnnulus → ClosedAnnulus} (G : ActualLift e) (a : ℝ) {p : ClosedStrip}
    (hp : G.toFun p = p) :
    ∃ q : ClosedStrip, q ∈ fundamentalRectangle a ∧
      G.toFun q = q ∧ annulusCover q = annulusCover p := by
  let j : ℤ := -⌊p.1 - a⌋
  let q : ClosedStrip := stripDeck j p
  have hfloor : (⌊p.1 - a⌋ : ℝ) ≤ p.1 - a := Int.floor_le _
  have hfloor' : p.1 - a < (⌊p.1 - a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : q.1 ∈ Icc a (a + 1) := by
    change p.1 + ((-⌊p.1 - a⌋ : ℤ) : ℝ) ∈ Icc a (a + 1)
    push_cast
    exact ⟨by linarith, by linarith⟩
  refine ⟨q, hx, ?_, (annulusCover_eq_iff_deck q p).mpr ⟨j, rfl⟩⟩
  change G.toFun (stripDeck j p) = stripDeck j p
  rw [actual_lift_commutes_deck G j p, hp]

/-- The actual original base fixed point gives a unique zero in this exact
fundamental rectangle of the corresponding translated lift, with its
actual boundary displacement homotopy data. -/
structure SoleFixedDeckRectangle {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (z : ClosedAnnulus) where
  shift : ℤ
  seam : ℝ
  seamIn : seam ∈ Ioo 0 1
  center : ClosedStrip
  centerAngle : center.1 ∈ Ioo seam (seam + 1)
  centerInterior : center ∈ stripInterior
  centerProjects : annulusCover center = z
  fixed_center : (integerShiftedLift F shift).toFun center = center
  sole_zero : ∀ p ∈ fundamentalRectangle seam,
    displacement (integerShiftedLift F shift) p = 0 → p = center
  bottom_nonzero : ∀ x, displacement (integerShiftedLift F shift) (x, bottomRadius) ≠ 0
  top_nonzero : ∀ x, displacement (integerShiftedLift F shift) (x, topRadius) ≠ 0
  seam_nonzero : ∀ r : Radius, displacement (integerShiftedLift F shift) (seam, r) ≠ 0
  boundary_null :
    (fundamentalBoundaryDisplacementLoop (integerShiftedLift F shift) seam
      bottom_nonzero top_nonzero seam_nonzero).Homotopic
        (Path.refl (displacementPoint (integerShiftedLift F shift) (seam, bottomRadius)
          (bottom_nonzero seam)))

/-- Construct the rectangle, deck class, center and sole-zero claim from the
actual original base hypothesis, without a supplied unique lift zero. -/
theorem exists_sole_fixed_deck_rectangle {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e)
    {z : ClosedAnnulus} (hz : z ∈ annulusInterior) (hfix : e z = z)
    (huniq : ∀ p, e p = p → p = z) : Nonempty (SoleFixedDeckRectangle F z) := by
  obtain ⟨p, hp⟩ := annulusCover_surjective z
  obtain ⟨k, hk⟩ := projected_fix_is_fix_of_some_integer_shift F (p := p) (by rwa [hp])
  let G := integerShiftedLift F k
  have hfin : {p : ClosedAnnulus | e p = p}.Finite :=
    (Set.finite_singleton z).subset (fun p hp' => huniq p hp')
  have hbf := original_boundary_free_of_unique_interior_fix hz huniq
  obtain ⟨a, ha, hbot, htop, hs, hnull⟩ :=
    signed_boundary_nullhomotopy_in_every_deck_class F he hfin hbf k
  obtain ⟨c, hc, hcf, hcp⟩ := fixed_point_has_representative_in_fundamental_rectangle G a hk
  have hcProj := hcp.trans hp
  have hcAngle : c.1 ∈ Ioo a (a + 1) := fixed_point_in_rectangle_is_angle_interior G hs hc hcf
  have hcInterior : c ∈ stripInterior := by
    change annulusCover c ∈ annulusInterior
    rwa [hcProj]
  refine ⟨⟨k, a, ha, c, hcAngle, hcInterior, hcProj, hcf, ?_, hbot, htop, hs, hnull⟩⟩
  intro q hq hqz
  have hqf := (displacement_zero_iff G q).mp hqz
  have hqAngle := fixed_point_in_rectangle_is_angle_interior G hs hq hqf
  exact annulusCover_injOn_fundamental_halfopen a
    ⟨hqAngle.1.le, hqAngle.2⟩ ⟨hcAngle.1.le, hcAngle.2⟩
    ((huniq _ (actual_lift_fixed_projects_fixed G hqf)).trans hcProj.symm)

#print axioms fixed_point_in_rectangle_is_angle_interior
#print axioms annulusCover_injOn_fundamental_halfopen
#print axioms fixed_point_has_representative_in_fundamental_rectangle
#print axioms exists_sole_fixed_deck_rectangle
end CannasHarness.Ch05AnnulusUniqueLiftZero
