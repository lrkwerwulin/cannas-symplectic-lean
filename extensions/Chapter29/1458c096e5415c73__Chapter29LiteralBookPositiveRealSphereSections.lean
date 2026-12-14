import CannasHarness.Chapter29LiteralBookAuthorSphereRatios

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1150000
noncomputable section

open Set Function Topology Complex
namespace CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios

/-- The exact positive original radius; the chart denominator is
the one already used by the actual Euclidean sphere inverse. -/
def bookSphereAuthorSectionRadius (z : ℂ) : ℝ :=
  Real.sqrt (2 / (Real.pi * bookRoundSphereDenominator z))

theorem bookSphereAuthorSectionRadius_pos (z : ℂ) :
    0 < bookSphereAuthorSectionRadius z :=
  Real.sqrt_pos.2 (div_pos (by norm_num)
    (mul_pos Real.pi_pos (bookRoundSphereDenominator_pos z)))

theorem bookSphereAuthorSectionRadius_sq (z : ℂ) :
    (bookSphereAuthorSectionRadius z)^2 =
      2 / (Real.pi * bookRoundSphereDenominator z) :=
  Real.sq_sqrt (div_nonneg (by norm_num)
    (mul_nonneg Real.pi_pos.le (bookRoundSphereDenominator_pos z).le))

def bookNorthAuthorAmbientSection (z : ℂ) : C2 :=
  ![(bookSphereAuthorSectionRadius z : ℂ),(bookSphereAuthorSectionRadius z : ℂ) * z]

def bookSouthAuthorAmbientSection (z : ℂ) : C2 :=
  ![(bookSphereAuthorSectionRadius z : ℂ) * z,(bookSphereAuthorSectionRadius z : ℂ)]

private theorem section_energy (z : ℂ) :
    Real.pi * (Complex.normSq (bookSphereAuthorSectionRadius z : ℂ) +
      Complex.normSq ((bookSphereAuthorSectionRadius z : ℂ) * z)) = 2 := by
  rw [Complex.normSq_mul,Complex.normSq_ofReal]
  calc
    _ = Real.pi * (bookSphereAuthorSectionRadius z)^2 * bookRoundSphereDenominator z := by
      unfold bookRoundSphereDenominator
      ring
    _ = 2 := by
      rw [bookSphereAuthorSectionRadius_sq]
      field_simp [Real.pi_ne_zero,(bookRoundSphereDenominator_pos z).ne']

def bookNorthAuthorSection (z : ℂ) : BookAuthorIntervalLevel :=
  ⟨bookNorthAuthorAmbientSection z,(bookAuthorLevel_iff_energy _).mpr (section_energy z)⟩

def bookSouthAuthorSection (z : ℂ) : BookAuthorIntervalLevel :=
  ⟨bookSouthAuthorAmbientSection z,(bookAuthorLevel_iff_energy _).mpr (by
    change Real.pi * (Complex.normSq ((bookSphereAuthorSectionRadius z : ℂ) * z) +
      Complex.normSq (bookSphereAuthorSectionRadius z : ℂ)) = 2
    rw [add_comm]
    exact section_energy z)⟩

theorem bookNorthAuthorSection_positive (z : ℂ) :
    ((bookNorthAuthorSection z).val 0).im = 0 ∧
      0 < ((bookNorthAuthorSection z).val 0).re :=
  ⟨Complex.ofReal_im _,bookSphereAuthorSectionRadius_pos z⟩

theorem bookSouthAuthorSection_positive (z : ℂ) :
    ((bookSouthAuthorSection z).val 1).im = 0 ∧
      0 < ((bookSouthAuthorSection z).val 1).re :=
  ⟨Complex.ofReal_im _,bookSphereAuthorSectionRadius_pos z⟩

theorem bookSphereAuthorSectionRadius_complex_ne (z : ℂ) :
    (bookSphereAuthorSectionRadius z : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (bookSphereAuthorSectionRadius_pos z).ne'

theorem bookNorthAuthorSection_source (z : ℂ) :
    bookAuthorOrbitProjection (bookNorthAuthorSection z) ∈ bookAuthorSphereNorthChart.source :=
  (bookAuthorSphereNorthChart_source_original _).2 (bookSphereAuthorSectionRadius_complex_ne z)

theorem bookSouthAuthorSection_source (z : ℂ) :
    bookAuthorOrbitProjection (bookSouthAuthorSection z) ∈ bookAuthorSphereSouthChart.source :=
  (bookAuthorSphereSouthChart_source_original _).2 (bookSphereAuthorSectionRadius_complex_ne z)

theorem bookNorthAuthorSection_chart (z : ℂ) :
    bookAuthorSphereNorthChart (bookAuthorOrbitProjection (bookNorthAuthorSection z)) = z := by
  rw [bookAuthorSphereNorthChart_ratio _ (bookSphereAuthorSectionRadius_complex_ne z)]
  change ((bookSphereAuthorSectionRadius z : ℂ) * z) / (bookSphereAuthorSectionRadius z : ℂ) = z
  exact mul_div_cancel_left₀ _ (bookSphereAuthorSectionRadius_complex_ne z)

theorem bookSouthAuthorSection_chart (z : ℂ) :
    bookAuthorSphereSouthChart (bookAuthorOrbitProjection (bookSouthAuthorSection z)) = z := by
  rw [bookAuthorSphereSouthChart_ratio _ (bookSphereAuthorSectionRadius_complex_ne z)]
  change ((bookSphereAuthorSectionRadius z : ℂ) * z) / (bookSphereAuthorSectionRadius z : ℂ) = z
  exact mul_div_cancel_left₀ _ (bookSphereAuthorSectionRadius_complex_ne z)

/-- On the inherited quotient these actual representatives are the
inverse of the pulled-back north chart, not just ratio identities. -/
theorem bookNorthAuthorSection_exact_inverse (z : ℂ) :
    bookAuthorOrbitProjection (bookNorthAuthorSection z) = bookAuthorSphereNorthChart.symm z := by
  calc
    bookAuthorOrbitProjection (bookNorthAuthorSection z) =
        bookAuthorSphereNorthChart.symm
          (bookAuthorSphereNorthChart (bookAuthorOrbitProjection (bookNorthAuthorSection z))) :=
      (bookAuthorSphereNorthChart.left_inv (bookNorthAuthorSection_source z)).symm
    _ = bookAuthorSphereNorthChart.symm z :=
      congrArg bookAuthorSphereNorthChart.symm (bookNorthAuthorSection_chart z)

theorem bookSouthAuthorSection_exact_inverse (z : ℂ) :
    bookAuthorOrbitProjection (bookSouthAuthorSection z) = bookAuthorSphereSouthChart.symm z := by
  calc
    bookAuthorOrbitProjection (bookSouthAuthorSection z) =
        bookAuthorSphereSouthChart.symm
          (bookAuthorSphereSouthChart (bookAuthorOrbitProjection (bookSouthAuthorSection z))) :=
      (bookAuthorSphereSouthChart.left_inv (bookSouthAuthorSection_source z)).symm
    _ = bookAuthorSphereSouthChart.symm z :=
      congrArg bookAuthorSphereSouthChart.symm (bookSouthAuthorSection_chart z)

theorem bookNorthAuthorSection_actual_sphere_inverse (z : ℂ) :
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookNorthAuthorSection z)) =
      bookNorthSphereChart.symm z := by
  exact congrArg bookAuthorDiagonalSphereHomeomorph (bookNorthAuthorSection_exact_inverse z) |>.trans
    (bookAuthorDiagonalSphereHomeomorph.apply_symm_apply (bookNorthSphereChart.symm z))

theorem bookSouthAuthorSection_actual_sphere_inverse (z : ℂ) :
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookSouthAuthorSection z)) =
      bookSouthSphereChart.symm z := by
  exact congrArg bookAuthorDiagonalSphereHomeomorph (bookSouthAuthorSection_exact_inverse z) |>.trans
    (bookAuthorDiagonalSphereHomeomorph.apply_symm_apply (bookSouthSphereChart.symm z))

#print axioms bookSphereAuthorSectionRadius_sq
#print axioms bookNorthAuthorSection
#print axioms bookSouthAuthorSection
#print axioms bookNorthAuthorSection_positive
#print axioms bookSouthAuthorSection_positive
#print axioms bookNorthAuthorSection_exact_inverse
#print axioms bookSouthAuthorSection_exact_inverse
#print axioms bookNorthAuthorSection_actual_sphere_inverse
#print axioms bookSouthAuthorSection_actual_sphere_inverse

end CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
