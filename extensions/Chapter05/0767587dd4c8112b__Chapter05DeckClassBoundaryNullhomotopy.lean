import CannasHarness.Chapter05ActualBoundaryDisplacementLoop

/-! A fixed point of the annulus may belong to a different deck class than a
given lift. Under absence of base boundary fixed points, every integer-shifted
lift has strict constant signs on both horizontal boundaries and a null
displacement loop on a suitable fundamental rectangle. This avoids assuming
that a future positive-index point belongs to a preselected lift. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology
namespace CannasHarness.Ch05DeckClassBoundaryNullhomotopy
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05PuncturedPlanePathCancellation Ch05ActualBoundaryDisplacementLoop

def integerShiftedLift {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (k : ℤ) : ActualLift e where
  toFun p := stripDeck k (F.toFun p)
  continuous_toFun := (stripDeck k).continuous.comp F.continuous_toFun
  projects p := ((annulusCover_eq_iff_deck _ _).mpr ⟨k, rfl⟩).trans (F.projects p)
  deck p := by
    have h := F.deck p
    change F.toFun (p.1 + 1, p.2) = ((F.toFun p).1 + 1, (F.toFun p).2) at h
    rw [h]
    apply Prod.ext
    · change (F.toFun p).1 + 1 + (k : ℝ) = (F.toFun p).1 + (k : ℝ) + 1
      ring
    · rfl

/-- A genuine base fixed point gives a literal fixed point of the corresponding
integer-shifted lift, with no assertion that the initial lift fixes it. -/
theorem projected_fix_is_fix_of_some_integer_shift {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) {p : ClosedStrip} (h : e (annulusCover p) = annulusCover p) :
    ∃ k : ℤ, (integerShiftedLift F k).toFun p = p := by
  obtain ⟨j, hj⟩ := (annulusCover_eq_iff_deck _ _).mp ((F.projects p).trans h)
  refine ⟨-j, ?_⟩
  change stripDeck (-j) (F.toFun p) = p
  rw [hj]
  apply Prod.ext
  · simp
  · rfl

def OriginalBoundaryFixedFree (e : ClosedAnnulus → ClosedAnnulus) : Prop :=
  (∀ c : AddCircle (1 : ℝ), e (c, bottomRadius) ≠ (c, bottomRadius)) ∧
  (∀ c : AddCircle (1 : ℝ), e (c, topRadius) ≠ (c, topRadius))

theorem original_boundary_free_of_unique_interior_fix {e : ClosedAnnulus → ClosedAnnulus}
    {z : ClosedAnnulus} (hz : z ∈ annulusInterior) (hun : ∀ p, e p = p → p = z) :
    OriginalBoundaryFixedFree e := by
  have hz' : (z.2 : ℝ) ∈ Ioo (-1) 1 := hz
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hr : (-1 : ℝ) = (z.2 : ℝ) :=
      congrArg (fun p : ClosedAnnulus => (p.2 : ℝ)) (hun (c, bottomRadius) hc)
    exact (ne_of_gt hz'.1) hr.symm
  · have hr : (1 : ℝ) = (z.2 : ℝ) :=
      congrArg (fun p : ClosedAnnulus => (p.2 : ℝ)) (hun (c, topRadius) hc)
    exact (ne_of_lt hz'.2) hr.symm

private theorem sign_of_boundary_no_base_fixed {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (b : Radius) (hb : ∀ x : ℝ, (F.toFun (x, b)).2 = b)
    (hfree : ∀ c : AddCircle (1 : ℝ), e (c, b) ≠ (c, b)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, 0 < s * (displacement F (x, b)).1 := by
  let f : ℝ → ℝ := fun x => (displacement F (x, b)).1
  have hf : Continuous f := continuous_fst.comp ((continuous_displacement F).comp
    (continuous_id.prodMk continuous_const))
  have hne : ∀ x ∈ (univ : Set ℝ), f x ≠ 0 := by
    intro x _ hx
    have h₁ : (F.toFun (x, b)).1 = x := sub_eq_zero.mp hx
    have h₂ := hb x
    have hxy : F.toFun (x, b) = (x, b) := Prod.ext h₁ h₂
    have hproj := (F.projects (x, b)).symm.trans (congrArg annulusCover hxy)
    exact hfree _ hproj
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio hf.continuousOn hne with hpos | hneg
  · exact ⟨1, Or.inl rfl, fun x => by simpa using hpos (mem_univ x)⟩
  · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
    have hx : f x < 0 := hneg (mem_univ x)
    simpa using neg_pos.mpr hx

private theorem displacement_nonzero_of_signed {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {p : ClosedStrip} {s : ℝ} (h : 0 < s * (displacement F p).1) :
    displacement F p ≠ 0 := by
  intro hzero
  rw [hzero] at h
  simp at h

/-- If the base boundary is fixed point free and its fixed set finite, the
actual boundary displacement loop is based-null in every deck class. No
opposite signs for an artificially shifted lift have been assumed. -/
theorem signed_boundary_nullhomotopy_in_every_deck_class
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) (hfin : {p : ClosedAnnulus | e p = p}.Finite)
    (hbf : OriginalBoundaryFixedFree e) (k : ℤ) :
    let G := integerShiftedLift F k
    ∃ a : ℝ, a ∈ Ioo 0 1 ∧
      ∃ (hbot : ∀ x, displacement G (x, bottomRadius) ≠ 0)
        (htop : ∀ x, displacement G (x, topRadius) ≠ 0)
        (hseam : ∀ r : Radius, displacement G (a, r) ≠ 0),
        (fundamentalBoundaryDisplacementLoop G a hbot htop hseam).Homotopic
          (Path.refl (displacementPoint G (a, bottomRadius) (hbot a))) := by
  let G := integerShiftedLift F k
  change ∃ a : ℝ, a ∈ Ioo 0 1 ∧
      ∃ (hbot : ∀ x, displacement G (x, bottomRadius) ≠ 0)
        (htop : ∀ x, displacement G (x, topRadius) ≠ 0)
        (hseam : ∀ r : Radius, displacement G (a, r) ≠ 0),
        (fundamentalBoundaryDisplacementLoop G a hbot htop hseam).Homotopic
          (Path.refl (displacementPoint G (a, bottomRadius) (hbot a)))
  obtain ⟨a, ha, hs⟩ := exists_vertical_seam_avoiding_lift_fixes G hfin
  obtain ⟨s, _, hl⟩ := sign_of_boundary_no_base_fixed G bottomRadius
    (actual_lift_preserves_bottom G he) hbf.1
  obtain ⟨t, _, hu⟩ := sign_of_boundary_no_base_fixed G topRadius
    (actual_lift_preserves_top G he) hbf.2
  refine ⟨a, ha, fun x => displacement_nonzero_of_signed (hl x),
    fun x => displacement_nonzero_of_signed (hu x), hs, ?_⟩
  exact fundamentalBoundaryDisplacement_nullhomotopic G a _ _ hs s t hl hu

#print axioms projected_fix_is_fix_of_some_integer_shift
#print axioms original_boundary_free_of_unique_interior_fix
#print axioms signed_boundary_nullhomotopy_in_every_deck_class
end CannasHarness.Ch05DeckClassBoundaryNullhomotopy
