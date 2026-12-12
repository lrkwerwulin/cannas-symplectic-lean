import CannasHarness.Chapter05PuncturedPlanePathCancellation
import CannasHarness.Chapter05ActualOpenAnnulusDynamics
import Mathlib.Order.Interval.Set.Infinite

/-! The literal displacement vector of the original closed-strip lift has
a nullhomotopic boundary loop on a fundamental rectangle when the seam
avoids the fixed set. The actual horizontal sides contract in strict
half-planes and the periodic vertical sides cancel. No winding-number
additivity or local/positive index is assumed or claimed here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology unitInterval
namespace CannasHarness.Ch05ActualBoundaryDisplacementLoop
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualOpenAnnulusDynamics Ch05PuncturedPlanePathCancellation

def displacement {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) (p : ClosedStrip) :
    ℝ × ℝ :=
  ((F.toFun p).1 - p.1, ((F.toFun p).2 : ℝ) - (p.2 : ℝ))

theorem continuous_displacement {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) :
    Continuous (displacement F) :=
  ((continuous_fst.comp F.continuous_toFun).sub continuous_fst).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp F.continuous_toFun)).sub
      (continuous_subtype_val.comp continuous_snd))

theorem displacement_zero_iff {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (p : ClosedStrip) : displacement F p = 0 ↔ F.toFun p = p := by
  constructor
  · intro h
    have h₁ := congrArg (fun z : ℝ × ℝ => z.1) h
    have h₂ := congrArg (fun z : ℝ × ℝ => z.2) h
    exact Prod.ext (sub_eq_zero.mp h₁) (Subtype.ext (sub_eq_zero.mp h₂))
  · intro h
    dsimp [displacement]
    rw [h]
    simp

theorem displacement_deck_invariant {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (k : ℤ) (p : ClosedStrip) :
    displacement F (stripDeck k p) = displacement F p := by
  simp only [displacement, actual_lift_commutes_deck]
  apply Prod.ext
  · change ((F.toFun p).1 + (k : ℝ)) - (p.1 + (k : ℝ)) = (F.toFun p).1 - p.1
    ring
  · rfl

def displacementPoint {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (p : ClosedStrip) (h : displacement F p ≠ 0) : PuncturedPlane := ⟨displacement F p, h⟩

/-- A finite set of fixed points of the actual annulus map leaves a fundamental
vertical seam free of fixed points of its same chosen lift. We avoid the
finite set of projected angular coordinates only to choose the cut. -/
theorem exists_vertical_seam_avoiding_lift_fixes {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (hfin : {p : ClosedAnnulus | e p = p}.Finite) :
    ∃ a : ℝ, a ∈ Ioo 0 1 ∧ ∀ r : Radius, displacement F (a, r) ≠ 0 := by
  let A : Set (AddCircle (1 : ℝ)) := Prod.fst '' {p : ClosedAnnulus | e p = p}
  have hA : A.Finite := hfin.image _
  let C := Ioo (0 : ℝ) 1
  letI : Infinite C := infinite_coe_iff.mpr (Ioo_infinite (by norm_num : (0 : ℝ) < 1))
  let g : C → AddCircle (1 : ℝ) := fun x => (x : ℝ)
  have hg : Injective g := by
    intro x y hxy
    have hx : (x : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨x.2.1.le, by simpa using x.2.2⟩
    have hy : (y : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨y.2.1.le, by simpa using y.2.2⟩
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp hxy)
  obtain ⟨a, ha⟩ := (hA.preimage hg.injOn).exists_notMem
  refine ⟨a, a.2, fun r hz => ?_⟩
  have hfix := (displacement_zero_iff F ((a : ℝ), r)).mp hz
  have hproj : e (annulusCover ((a : ℝ), r)) = annulusCover ((a : ℝ), r) := by
    rw [← F.projects, hfix]
  exact ha ⟨annulusCover ((a : ℝ), r), hproj, rfl⟩

def radiusAt (t : I) : Radius :=
  ⟨2 * (t : ℝ) - 1, by linarith [t.property.1], by linarith [t.property.2]⟩

theorem continuous_radiusAt : Continuous radiusAt :=
  ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _

@[simp] theorem radiusAt_zero : radiusAt 0 = bottomRadius := by
  apply Subtype.ext
  norm_num [radiusAt, bottomRadius]

@[simp] theorem radiusAt_one : radiusAt 1 = topRadius := by
  apply Subtype.ext
  norm_num [radiusAt, topRadius]

/-- Literal left-to-right displacement on the given horizontal side,
as a based loop by genuine deck invariance. -/
def horizontalDisplacementLoop {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (a : ℝ) (b : Radius) (h : ∀ x, displacement F (x, b) ≠ 0) :
    Path (displacementPoint F (a, b) (h a)) (displacementPoint F (a, b) (h a)) where
  toFun t := displacementPoint F (a + (t : ℝ), b) (h _)
  continuous_toFun := ((continuous_displacement F).comp
    ((continuous_const.add continuous_subtype_val).prodMk continuous_const)).subtype_mk _
  source' := by
    apply Subtype.ext
    change displacement F (a + ((0 : I) : ℝ), b) = displacement F (a, b)
    simp
  target' := by
    apply Subtype.ext
    change displacement F (a + ((1 : I) : ℝ), b) = displacement F (a, b)
    simpa using displacement_deck_invariant F 1 (a, b)

/-- Actual vertical displacement at the integer-translated seam. Its endpoint
values agree with those of the untranslated seam by deck invariance. -/
def verticalDisplacementPath {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (a : ℝ) (h : ∀ r : Radius, displacement F (a, r) ≠ 0) (k : ℤ) :
    Path (displacementPoint F (a, bottomRadius) (h bottomRadius))
      (displacementPoint F (a, topRadius) (h topRadius)) where
  toFun t := displacementPoint F (stripDeck k (a, radiusAt t))
    (fun hzero => h (radiusAt t) ((displacement_deck_invariant F k (a, radiusAt t)).symm.trans hzero))
  continuous_toFun := (((continuous_displacement F).comp (stripDeck k).continuous).comp
    (continuous_const.prodMk continuous_radiusAt)).subtype_mk _
  source' := by
    apply Subtype.ext
    change displacement F (stripDeck k (a, radiusAt 0)) = displacement F (a, bottomRadius)
    rw [displacement_deck_invariant, radiusAt_zero]
  target' := by
    apply Subtype.ext
    change displacement F (stripDeck k (a, radiusAt 1)) = displacement F (a, topRadius)
    rw [displacement_deck_invariant, radiusAt_one]

theorem verticalDisplacementPath_deck_eq {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (a : ℝ) (h : ∀ r : Radius, displacement F (a, r) ≠ 0) (k j : ℤ) :
    verticalDisplacementPath F a h k = verticalDisplacementPath F a h j := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact (displacement_deck_invariant F k (a, radiusAt t)).trans
    (displacement_deck_invariant F j (a, radiusAt t)).symm

/-- Counterclockwise traversal of the literal fundamental rectangle's
displacement: bottom, right, reversed top, reversed left. -/
def fundamentalBoundaryDisplacementLoop {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (a : ℝ)
    (hbot : ∀ x, displacement F (x, bottomRadius) ≠ 0)
    (htop : ∀ x, displacement F (x, topRadius) ≠ 0)
    (hseam : ∀ r : Radius, displacement F (a, r) ≠ 0) :
    Path (displacementPoint F (a, bottomRadius) (hbot a))
      (displacementPoint F (a, bottomRadius) (hbot a)) :=
  (horizontalDisplacementLoop F a bottomRadius hbot).trans
    ((verticalDisplacementPath F a hseam 1).trans
      ((horizontalDisplacementLoop F a topRadius htop).symm.trans
        (verticalDisplacementPath F a hseam 0).symm))

/-- Nullhomotopy in the actual punctured plane, not just a zero line integral
under a differentiability hypothesis. Each signed horizontal side contracts,
and the equal right and left displacement paths backtrack. -/
theorem fundamentalBoundaryDisplacement_nullhomotopic
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) (a : ℝ)
    (hbot : ∀ x, displacement F (x, bottomRadius) ≠ 0)
    (htop : ∀ x, displacement F (x, topRadius) ≠ 0)
    (hseam : ∀ r : Radius, displacement F (a, r) ≠ 0)
    (s t : ℝ)
    (hl : ∀ x, 0 < s * (displacement F (x, bottomRadius)).1)
    (hu : ∀ x, 0 < t * (displacement F (x, topRadius)).1) :
    (fundamentalBoundaryDisplacementLoop F a hbot htop hseam).Homotopic
      (Path.refl (displacementPoint F (a, bottomRadius) (hbot a))) := by
  have H₁ := signed_halfplane_loop_contracts (horizontalDisplacementLoop F a bottomRadius hbot)
    s (fun z => hl (a + (z : ℝ)))
  have H₂ := signed_halfplane_loop_contracts (horizontalDisplacementLoop F a topRadius htop)
    t (fun z => hu (a + (z : ℝ)))
  let L := verticalDisplacementPath F a hseam 0
  have hv : verticalDisplacementPath F a hseam 1 = L := verticalDisplacementPath_deck_eq F a hseam 1 0
  unfold fundamentalBoundaryDisplacementLoop
  rw [hv]
  have H := H₁.hcomp ((Path.Homotopic.refl L).hcomp
    (H₂.symm₂.hcomp (Path.Homotopic.refl L.symm)))
  rw [Path.refl_symm] at H
  exact H.trans (based_backtrack_with_pauses L)

private theorem pos_mul_first_ne_zero {v : ℝ × ℝ} {s : ℝ} (h : 0 < s * v.1) : v ≠ 0 := by
  rintro rfl
  simp at h

/-- Under the finite-fixed-set reduction and either opposite twist orientation,
the actual fundamental-rectangle displacement loop has zero homotopy class. -/
theorem finite_opposite_twist_has_null_boundary
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (hfin : {p : ClosedAnnulus | e p = p}.Finite)
    (ht : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
            (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
          ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
            (∀ x, (F.toFun (x, topRadius)).1 < x))) :
    ∃ a : ℝ, a ∈ Ioo 0 1 ∧
      ∃ (hbot : ∀ x, displacement F (x, bottomRadius) ≠ 0)
        (htop : ∀ x, displacement F (x, topRadius) ≠ 0)
        (hseam : ∀ r : Radius, displacement F (a, r) ≠ 0),
        (fundamentalBoundaryDisplacementLoop F a hbot htop hseam).Homotopic
          (Path.refl (displacementPoint F (a, bottomRadius) (hbot a))) := by
  obtain ⟨a, ha, hs⟩ := exists_vertical_seam_avoiding_lift_fixes F hfin
  obtain ⟨s, t, hl, hu⟩ : ∃ s t : ℝ,
      (∀ x, 0 < s * (displacement F (x, bottomRadius)).1) ∧
      (∀ x, 0 < t * (displacement F (x, topRadius)).1) := by
    rcases ht with ⟨hb, ht⟩ | ⟨hb, ht⟩
    · refine ⟨-1, 1, ?_, ?_⟩
      · intro x; simp [displacement]; linarith [hb x]
      · intro x; simp [displacement]; linarith [ht x]
    · refine ⟨1, -1, ?_, ?_⟩
      · intro x; simp [displacement]; linarith [hb x]
      · intro x; simp [displacement]; linarith [ht x]
  refine ⟨a, ha, fun x => pos_mul_first_ne_zero (hl x), fun x => pos_mul_first_ne_zero (hu x), hs, ?_⟩
  exact fundamentalBoundaryDisplacement_nullhomotopic F a _ _ hs s t hl hu

#print axioms displacement_zero_iff
#print axioms displacement_deck_invariant
#print axioms exists_vertical_seam_avoiding_lift_fixes
#print axioms verticalDisplacementPath_deck_eq
#print axioms fundamentalBoundaryDisplacement_nullhomotopic
#print axioms finite_opposite_twist_has_null_boundary
end CannasHarness.Ch05ActualBoundaryDisplacementLoop
