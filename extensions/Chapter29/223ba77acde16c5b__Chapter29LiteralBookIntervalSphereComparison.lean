import CannasHarness.Chapter29LiteralBookAuthorLevelSphere

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Function Topology Complex ComplexConjugate
namespace CannasHarness.Chapter29LiteralBookIntervalSphereComparison

open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere

def bookFirstAuthorRadius (h : BookHeight) : ℝ := Real.sqrt ((1 + h.val) / Real.pi)
def bookSecondAuthorRadius (h : BookHeight) : ℝ := Real.sqrt ((1 - h.val) / Real.pi)

theorem bookFirstAuthorRadius_sq (h : BookHeight) :
    bookFirstAuthorRadius h ^ 2 = (1 + h.val) / Real.pi :=
  Real.sq_sqrt (div_nonneg (by linarith [h.property.1]) Real.pi_pos.le)

theorem bookSecondAuthorRadius_sq (h : BookHeight) :
    bookSecondAuthorRadius h ^ 2 = (1 - h.val) / Real.pi :=
  Real.sq_sqrt (div_nonneg (by linarith [h.property.2]) Real.pi_pos.le)

theorem bookAuthorRadii_product (h : BookHeight) :
    Real.pi * bookFirstAuthorRadius h * bookSecondAuthorRadius h = bookLatitudeRadius h := by
  have hsq :
      (Real.pi * bookFirstAuthorRadius h * bookSecondAuthorRadius h)^2 =
        bookLatitudeRadius h ^ 2 := by
    rw [mul_pow,mul_pow,bookFirstAuthorRadius_sq,bookSecondAuthorRadius_sq,bookLatitudeRadius_sq]
    field_simp [Real.pi_ne_zero]
    ring
  have hn : 0 ≤ Real.pi * bookFirstAuthorRadius h * bookSecondAuthorRadius h :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hg := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rwa [abs_of_nonneg hn,abs_of_nonneg (bookLatitudeRadius_nonneg h)] at hg

/-- The actual radii in the author's two ambient complex coordinates.
The first component is chosen nonnegative and the second carries the
observable relative phase; the formula also makes sense at both poles. -/
def bookAuthorPolarRepresentative (x : BookCylinder) : BookAuthorIntervalLevel :=
  ⟨![(bookFirstAuthorRadius x.2 : ℂ),(bookSecondAuthorRadius x.2 : ℂ) * x.1.val],by
    apply (bookAuthorLevel_iff_energy _).mpr
    change Real.pi * (Complex.normSq (bookFirstAuthorRadius x.2 : ℂ) +
      Complex.normSq ((bookSecondAuthorRadius x.2 : ℂ) * x.1.val)) = 2
    rw [Complex.normSq_mul,bookPhase_normSq,mul_one,Complex.normSq_ofReal,Complex.normSq_ofReal,
      ← pow_two,← pow_two,bookFirstAuthorRadius_sq,bookSecondAuthorRadius_sq]
    field_simp [Real.pi_ne_zero]
    ring⟩

theorem bookAuthorPolarRepresentative_continuous : Continuous bookAuthorPolarRepresentative := by
  have hh : Continuous (fun x : BookCylinder => x.2.val) := continuous_subtype_val.comp continuous_snd
  have hf : Continuous (fun x : BookCylinder => (bookFirstAuthorRadius x.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_const.add hh).div_const _))
  have hs : Continuous (fun x : BookCylinder => (bookSecondAuthorRadius x.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_const.sub hh).div_const _))
  have hv : Continuous (fun x : BookCylinder => (![(bookFirstAuthorRadius x.2 : ℂ),
      (bookSecondAuthorRadius x.2 : ℂ) * x.1.val] : C2)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hf
    · exact hs.mul (continuous_subtype_val.comp continuous_fst)
  exact hv.subtype_mk _

theorem bookAuthorPolarRepresentative_sphere (x : BookCylinder) :
    bookAuthorLevelSphere (bookAuthorPolarRepresentative x) = bookCylinderLatitude x := by
  apply bookSpherePoint_eq_of_coordinates
  · rw [bookAuthorLevelSphere_horizontal,bookCylinderLatitude_horizontal]
    change (Real.pi : ℂ) * conj (bookFirstAuthorRadius x.2 : ℂ) *
      ((bookSecondAuthorRadius x.2 : ℂ) * x.1.val) = (bookLatitudeRadius x.2 : ℂ) * x.1.val
    rw [Complex.conj_ofReal]
    calc
      _ = (↑(Real.pi * bookFirstAuthorRadius x.2 * bookSecondAuthorRadius x.2) : ℂ) * x.1.val := by
        push_cast
        ring
      _ = _ := by rw [bookAuthorRadii_product]
  · rw [bookAuthorLevelSphere_height,bookCylinderLatitude_height]
    change -1 + Real.pi * Complex.normSq (bookFirstAuthorRadius x.2 : ℂ) = x.2.val
    rw [Complex.normSq_ofReal,← pow_two,bookFirstAuthorRadius_sq]
    field_simp [Real.pi_ne_zero]
    ring

/-- The same actual two-coordinate sphere map is onto, via the book's
latitude representatives with their literal author radii. -/
theorem bookAuthorLevelSphere_surjective : Surjective bookAuthorLevelSphere := by
  intro p
  obtain ⟨x,hx⟩ := bookCylinderLatitude_surjective p
  exact ⟨bookAuthorPolarRepresentative x,(bookAuthorPolarRepresentative_sphere x).trans hx⟩

def bookAuthorDiagonalSetoid : Setoid BookAuthorIntervalLevel := Setoid.ker bookAuthorLevelSphere

theorem bookAuthorDiagonalSetoid_iff (w v : BookAuthorIntervalLevel) :
    bookAuthorDiagonalSetoid.r w v ↔ BookAuthorDiagonalRelated w v :=
  bookAuthorLevelSphere_equal_iff w v

abbrev BookAuthorDiagonalQuotient := Quotient bookAuthorDiagonalSetoid

def bookAuthorOrbitProjection : BookAuthorIntervalLevel → BookAuthorDiagonalQuotient := Quotient.mk _

def bookAuthorDiagonalToSphere : BookAuthorDiagonalQuotient → BookRoundSphere :=
  Quotient.lift bookAuthorLevelSphere (fun _ _ h => h)

theorem bookAuthorDiagonalToSphere_continuous : Continuous bookAuthorDiagonalToSphere :=
  bookAuthorLevelSphere_continuous.quotient_lift _

theorem bookAuthorDiagonalToSphere_bijective : Bijective bookAuthorDiagonalToSphere := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => exact Quotient.sound h
  · intro p
    obtain ⟨w,hw⟩ := bookAuthorLevelSphere_surjective p
    exact ⟨bookAuthorOrbitProjection w,hw⟩

theorem bookAuthorPolarOrbit_surjective :
    Surjective (bookAuthorOrbitProjection ∘ bookAuthorPolarRepresentative) := by
  intro q
  obtain ⟨x,hx⟩ := bookCylinderLatitude_surjective (bookAuthorDiagonalToSphere q)
  refine ⟨x,bookAuthorDiagonalToSphere_bijective.1 ?_⟩
  exact (bookAuthorPolarRepresentative_sphere x).trans hx

/-- The genuine diagonal phase quotient of the literal author level
is homeomorphic to the actual Euclidean sphere. Compactness follows
from the actual continuous cylinder representatives, not an assumed
projective comparison. -/
def bookAuthorDiagonalSphereHomeomorph : BookAuthorDiagonalQuotient ≃ₜ BookRoundSphere := by
  letI : CompactSpace BookUnitPhase := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  letI : CompactSpace BookHeight := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace BookAuthorDiagonalQuotient :=
    Function.Surjective.compactSpace
      ((show Continuous bookAuthorOrbitProjection from continuous_quotient_mk').comp
        bookAuthorPolarRepresentative_continuous) bookAuthorPolarOrbit_surjective
  exact (show Continuous (Equiv.ofBijective bookAuthorDiagonalToSphere bookAuthorDiagonalToSphere_bijective)
    from bookAuthorDiagonalToSphere_continuous).homeoOfEquivCompactToT2

theorem bookAuthorDiagonalSphereHomeomorph_on_original (w : BookAuthorIntervalLevel) :
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w) = bookAuthorLevelSphere w := rfl

/-- Exact identification of the book's two-end collapse with the
original author-coordinate diagonal orbit reduction. -/
def bookCollapsedCylinderToAuthor : BookCollapsedCylinder ≃ₜ BookAuthorDiagonalQuotient :=
  bookCylinderCollapseHomeomorph.trans bookAuthorDiagonalSphereHomeomorph.symm

theorem bookCollapsedCylinderToAuthor_on_original (x : BookCylinder) :
    bookCollapsedCylinderToAuthor (Quotient.mk _ x) =
      bookAuthorOrbitProjection (bookAuthorPolarRepresentative x) := by
  apply bookAuthorDiagonalSphereHomeomorph.injective
  change bookAuthorDiagonalSphereHomeomorph
    (bookAuthorDiagonalSphereHomeomorph.symm (bookCylinderLatitude x)) =
    bookAuthorLevelSphere (bookAuthorPolarRepresentative x)
  rw [Homeomorph.apply_symm_apply,bookAuthorPolarRepresentative_sphere]

theorem bookCollapsedCylinderToAuthor_height (x : BookCylinder) :
    bookSphereHeight (bookAuthorDiagonalSphereHomeomorph (bookCollapsedCylinderToAuthor (Quotient.mk _ x))) =
      x.2.val := by
  rw [bookCollapsedCylinderToAuthor_on_original,bookAuthorDiagonalSphereHomeomorph_on_original,
    bookAuthorPolarRepresentative_sphere,bookCylinderLatitude_height]

/-- The literal residual phase representative is (1,u). -/
def bookAuthorResidualRotation (u : BookUnitPhase) (w : BookAuthorIntervalLevel) : BookAuthorIntervalLevel :=
  ⟨![w.val 0,u.val*w.val 1],by
    apply (bookAuthorLevel_iff_energy _).mpr
    change Real.pi * (Complex.normSq (w.val 0) + Complex.normSq (u.val * w.val 1)) = 2
    rw [Complex.normSq_mul,bookPhase_normSq,one_mul]
    exact bookAuthorLevel_energy w⟩

theorem bookAuthorResidualRotation_sphere (u : BookUnitPhase) (w : BookAuthorIntervalLevel) :
    bookSphereHorizontal (bookAuthorLevelSphere (bookAuthorResidualRotation u w)) =
      u.val * bookSphereHorizontal (bookAuthorLevelSphere w) ∧
    bookSphereHeight (bookAuthorLevelSphere (bookAuthorResidualRotation u w)) =
      bookSphereHeight (bookAuthorLevelSphere w) := by
  refine ⟨?_,rfl⟩
  simp only [bookAuthorLevelSphere_horizontal,bookAuthorLevelHorizontal]
  change (Real.pi : ℂ) * conj (w.val 0) * (u.val * w.val 1) =
    u.val * ((Real.pi : ℂ) * conj (w.val 0) * w.val 1)
  ring

#print axioms bookAuthorRadii_product
#print axioms bookAuthorPolarRepresentative_continuous
#print axioms bookAuthorPolarRepresentative_sphere
#print axioms bookAuthorLevelSphere_surjective
#print axioms bookAuthorDiagonalSetoid_iff
#print axioms bookAuthorDiagonalSphereHomeomorph
#print axioms bookAuthorDiagonalSphereHomeomorph_on_original
#print axioms bookCollapsedCylinderToAuthor
#print axioms bookCollapsedCylinderToAuthor_on_original
#print axioms bookCollapsedCylinderToAuthor_height
#print axioms bookAuthorResidualRotation_sphere
end CannasHarness.Chapter29LiteralBookIntervalSphereComparison
