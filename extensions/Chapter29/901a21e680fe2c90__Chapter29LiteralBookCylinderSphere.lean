import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Topology

namespace CannasHarness.Chapter29LiteralBookCylinderSphere

/-- The actual geometric unit circle in the complex plane. -/
abbrev BookUnitPhase : Type := Metric.sphere (0 : ℂ) 1
abbrev BookHeight : Type := Set.Icc (-1 : ℝ) 1
abbrev BookCylinder : Type := BookUnitPhase × BookHeight
abbrev BookEuclidean3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The actual Euclidean unit sphere in three dimensions. -/
abbrev BookRoundSphere : Type := Metric.sphere (0 : BookEuclidean3) 1

theorem bookPhase_norm (u : BookUnitPhase) : ‖(u : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

theorem bookPhase_normSq (u : BookUnitPhase) : Complex.normSq (u : ℂ) = 1 := by
  rw [Complex.normSq_eq_norm_sq,bookPhase_norm]
  norm_num

def bookPhasePoint (z : ℂ) (hz : ‖z‖ = 1) : BookUnitPhase :=
  ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩

def bookSphereVector (z : ℂ) (h : ℝ) : BookEuclidean3 :=
  WithLp.toLp 2 ![z.re,z.im,h]

theorem bookSphereVector_normSq (z : ℂ) (h : ℝ) :
    ‖bookSphereVector z h‖ ^ 2 = Complex.normSq z + h ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three,bookSphereVector,Complex.normSq_apply,Real.norm_eq_abs,sq_abs]
  ring

theorem bookSphereVector_continuous : Continuous (fun p : ℂ × ℝ => bookSphereVector p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact continuous_snd

def bookSpherePoint (z : ℂ) (h : ℝ) (hu : Complex.normSq z + h^2 = 1) : BookRoundSphere :=
  ⟨bookSphereVector z h,mem_sphere_zero_iff_norm.mpr (by
    have e := (bookSphereVector_normSq z h).trans hu
    have hnn := norm_nonneg (bookSphereVector z h)
    have ea := (sq_eq_sq_iff_abs_eq_abs _ (1 : ℝ)).mp (by simpa using e)
    simpa only [abs_of_nonneg hnn,abs_one] using ea)⟩

def bookSphereHorizontal (p : BookRoundSphere) : ℂ := ⟨p.val 0,p.val 1⟩
def bookSphereHeight (p : BookRoundSphere) : ℝ := p.val 2

@[simp] theorem bookSpherePoint_horizontal (z : ℂ) (h : ℝ) (hu : Complex.normSq z + h^2 = 1) :
    bookSphereHorizontal (bookSpherePoint z h hu) = z := by
  apply Complex.ext <;> rfl

@[simp] theorem bookSpherePoint_height (z : ℂ) (h : ℝ) (hu : Complex.normSq z + h^2 = 1) :
    bookSphereHeight (bookSpherePoint z h hu) = h := rfl

theorem bookSpherePoint_eq_of_coordinates {p q : BookRoundSphere}
    (hz : bookSphereHorizontal p = bookSphereHorizontal q) (hh : bookSphereHeight p = bookSphereHeight q) :
    p = q := by
  apply Subtype.ext
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  funext i
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact hh

theorem bookSphere_coordinates_energy (p : BookRoundSphere) :
    Complex.normSq (bookSphereHorizontal p) + bookSphereHeight p ^ 2 = 1 := by
  have h : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have h3 : bookSphereVector (bookSphereHorizontal p) (bookSphereHeight p) = p.val := by
    apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext i
    fin_cases i <;> rfl
  rw [← bookSphereVector_normSq,h3,h]
  norm_num

theorem bookSphereHeight_mem (p : BookRoundSphere) : bookSphereHeight p ∈ Icc (-1 : ℝ) 1 := by
  have h := bookSphere_coordinates_energy p
  have hn := Complex.normSq_nonneg (bookSphereHorizontal p)
  exact ⟨by nlinarith,by nlinarith⟩

def bookLatitudeRadius (h : BookHeight) : ℝ := Real.sqrt (1 - h.val^2)

theorem bookLatitudeRadius_nonneg (h : BookHeight) : 0 ≤ bookLatitudeRadius h :=
  Real.sqrt_nonneg _

theorem bookLatitudeRadius_sq (h : BookHeight) : bookLatitudeRadius h ^ 2 = 1 - h.val^2 :=
  Real.sq_sqrt (by nlinarith [h.property.1,h.property.2])

theorem bookLatitudeRadius_eq_zero_iff (h : BookHeight) :
    bookLatitudeRadius h = 0 ↔ h.val = -1 ∨ h.val = 1 := by
  constructor
  · intro hh
    have e : h.val^2 = 1 := by nlinarith [bookLatitudeRadius_sq h]
    have ea : |h.val| = 1 := by simpa using (sq_eq_sq_iff_abs_eq_abs _ (1 : ℝ)).mp (by simpa using e)
    by_cases hn : h.val < 0
    · left
      rw [abs_of_neg hn] at ea
      linarith
    · right
      rwa [abs_of_nonneg (le_of_not_gt hn)] at ea
  · rintro (hh|hh)
    · simp [bookLatitudeRadius,hh]
    · simp [bookLatitudeRadius,hh]

/-- Literal book latitude map from the closed cylinder, without
substituting a different phase group or a projective coordinate. -/
def bookCylinderLatitude (x : BookCylinder) : BookRoundSphere :=
  bookSpherePoint ((bookLatitudeRadius x.2 : ℂ) * x.1.val) x.2.val (by
    rw [Complex.normSq_mul,Complex.normSq_ofReal,bookPhase_normSq,mul_one,← pow_two,
      bookLatitudeRadius_sq]
    ring)

@[simp] theorem bookCylinderLatitude_height (x : BookCylinder) :
    bookSphereHeight (bookCylinderLatitude x) = x.2.val := rfl

@[simp] theorem bookCylinderLatitude_horizontal (x : BookCylinder) :
    bookSphereHorizontal (bookCylinderLatitude x) =
      (bookLatitudeRadius x.2 : ℂ) * x.1.val :=
  bookSpherePoint_horizontal _ _ _

theorem bookCylinderLatitude_continuous : Continuous bookCylinderLatitude := by
  have h : Continuous (fun x : BookCylinder => x.2.val) := continuous_subtype_val.comp continuous_snd
  have hr : Continuous (fun x : BookCylinder => bookLatitudeRadius x.2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (h.pow 2))
  have hc : Continuous (fun x : BookCylinder =>
      (bookLatitudeRadius x.2 : ℂ) * x.1.val) :=
    (Complex.continuous_ofReal.comp hr).mul (continuous_subtype_val.comp continuous_fst)
  exact (bookSphereVector_continuous.comp (hc.prodMk h)).subtype_mk _

/-- The map identifies all phases on each of the two ends separately,
and no different phases over any interior height. -/
theorem bookCylinderLatitude_equal_iff (x y : BookCylinder) :
    bookCylinderLatitude x = bookCylinderLatitude y ↔
      x.2 = y.2 ∧ (x.1 = y.1 ∨ x.2.val = -1 ∨ x.2.val = 1) := by
  constructor
  · intro he
    have hh : x.2 = y.2 := Subtype.ext
      (by simpa only [bookCylinderLatitude_height] using congrArg bookSphereHeight he)
    refine ⟨hh,?_⟩
    by_cases hz : bookLatitudeRadius x.2 = 0
    · exact Or.inr ((bookLatitudeRadius_eq_zero_iff x.2).mp hz)
    · left
      have eh := congrArg bookSphereHorizontal he
      simp only [bookCylinderLatitude_horizontal,← hh] at eh
      exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz) eh)
  · rintro ⟨hh,he⟩
    apply bookSpherePoint_eq_of_coordinates
    · rw [bookCylinderLatitude_horizontal,bookCylinderLatitude_horizontal,← hh]
      rcases he with he | he
      · rw [he]
      · rw [(bookLatitudeRadius_eq_zero_iff x.2).mpr he]
        simp
    · simp only [bookCylinderLatitude_height,hh]

theorem bookCylinderLatitude_surjective : Surjective bookCylinderLatitude := by
  intro p
  let h : BookHeight := ⟨bookSphereHeight p,bookSphereHeight_mem p⟩
  let z := bookSphereHorizontal p
  have hR : ‖z‖ = bookLatitudeRadius h := by
    have hsq : ‖z‖^2 = bookLatitudeRadius h^2 := by
      rw [← Complex.normSq_eq_norm_sq,bookLatitudeRadius_sq]
      change Complex.normSq (bookSphereHorizontal p) = 1 - bookSphereHeight p ^ 2
      linarith [bookSphere_coordinates_energy p]
    have ht := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
    rwa [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (bookLatitudeRadius_nonneg _)] at ht
  by_cases hzero : bookLatitudeRadius h = 0
  · have hz : z=0 := norm_eq_zero.mp (hR.trans hzero)
    refine ⟨(bookPhasePoint 1 (by simp),h),bookSpherePoint_eq_of_coordinates ?_ rfl⟩
    rw [bookCylinderLatitude_horizontal]
    change (bookLatitudeRadius h : ℂ) * 1 = z
    simp [hzero,hz]
  · have hn : ‖z / (bookLatitudeRadius h : ℂ)‖ = 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bookLatitudeRadius_nonneg _),hR]
      exact div_self hzero
    refine ⟨(bookPhasePoint _ hn,h),bookSpherePoint_eq_of_coordinates ?_ rfl⟩
    rw [bookCylinderLatitude_horizontal]
    change (bookLatitudeRadius h : ℂ) * (z / (bookLatitudeRadius h : ℂ)) = z
    rw [mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hzero)]

/-- The literal quotient that collapses each end circle, expressed
as the kernel setoid and calibrated above to the exact endpoint relation. -/
def bookCylinderCollapseSetoid : Setoid BookCylinder := Setoid.ker bookCylinderLatitude

abbrev BookCollapsedCylinder := Quotient bookCylinderCollapseSetoid

def bookCylinderCollapseMap : BookCollapsedCylinder → BookRoundSphere :=
  Quotient.lift bookCylinderLatitude (fun _ _ h => h)

theorem bookCylinderCollapseMap_continuous : Continuous bookCylinderCollapseMap :=
  bookCylinderLatitude_continuous.quotient_lift _

theorem bookCylinderCollapseMap_bijective : Bijective bookCylinderCollapseMap := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => exact Quotient.sound h
  · intro p
    obtain ⟨x,hx⟩ := bookCylinderLatitude_surjective p
    exact ⟨Quotient.mk _ x,hx⟩

def bookCylinderCollapseHomeomorph : BookCollapsedCylinder ≃ₜ BookRoundSphere := by
  letI : CompactSpace BookUnitPhase := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  letI : CompactSpace BookHeight := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (show Continuous (Equiv.ofBijective bookCylinderCollapseMap bookCylinderCollapseMap_bijective)
      from bookCylinderCollapseMap_continuous).homeoOfEquivCompactToT2

theorem bookCylinderCollapseHomeomorph_on_original (x : BookCylinder) :
    bookCylinderCollapseHomeomorph (Quotient.mk _ x) = bookCylinderLatitude x := rfl

#print axioms bookSphereVector_normSq
#print axioms bookSphereVector_continuous
#print axioms bookSphere_coordinates_energy
#print axioms bookSphereHeight_mem
#print axioms bookLatitudeRadius_eq_zero_iff
#print axioms bookCylinderLatitude_continuous
#print axioms bookCylinderLatitude_equal_iff
#print axioms bookCylinderLatitude_surjective
#print axioms bookCylinderCollapseHomeomorph
#print axioms bookCylinderCollapseHomeomorph_on_original
end CannasHarness.Chapter29LiteralBookCylinderSphere
