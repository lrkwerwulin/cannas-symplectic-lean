import CannasHarness.Chapter29LiteralBookIntervalSphereComparison
import CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section

open Set Function Topology Complex ComplexConjugate
open scoped ContDiff
namespace CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts

/-- The original book uses the unit-period real clock: 2πi, not i. -/
def bookSpherePeriodRate : ℂ := 2 * (Real.pi : ℂ) * Complex.I

def bookSphereRateInPoleChart (south : Bool) : ℂ :=
  if south then -bookSpherePeriodRate else bookSpherePeriodRate

def bookSpherePoleCharacter (south : Bool) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * bookSphereRateInPoleChart south)

theorem bookSpherePoleCharacter_zero (south : Bool) : bookSpherePoleCharacter south 0 = 1 := by
  simp [bookSpherePoleCharacter]

theorem bookSpherePoleCharacter_add (south : Bool) (t u : ℝ) :
    bookSpherePoleCharacter south (t+u) =
      bookSpherePoleCharacter south t * bookSpherePoleCharacter south u := by
  simp only [bookSpherePoleCharacter,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem bookSphereNorthCharacter_one : bookSpherePoleCharacter false 1 = 1 := by
  unfold bookSpherePoleCharacter bookSphereRateInPoleChart bookSpherePeriodRate
  simp [Complex.exp_two_pi_mul_I]

theorem bookSphereSouthCharacter_conj (t : ℝ) :
    bookSpherePoleCharacter true t = conj (bookSpherePoleCharacter false t) := by
  have he : conj ((t : ℂ) * bookSpherePeriodRate) = (t : ℂ) * (-bookSpherePeriodRate) := by
    simp [bookSpherePeriodRate,map_mul,Complex.conj_ofNat]
  change Complex.exp ((t : ℂ) * (-bookSpherePeriodRate)) =
    conj (Complex.exp ((t : ℂ) * bookSpherePeriodRate))
  rw [← Complex.exp_conj,he]

theorem bookSpherePoleCharacter_contDiff (south : Bool) :
    ContDiff ℝ ∞ (bookSpherePoleCharacter south) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ) * bookSphereRateInPoleChart south) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp h

theorem bookSpherePoleCharacter_hasDerivAt (south : Bool) (t : ℝ) :
    HasDerivAt (bookSpherePoleCharacter south)
      (bookSpherePoleCharacter south t * bookSphereRateInPoleChart south) t := by
  let L : ℝ →L[ℝ] ℂ := bookSphereRateInPoleChart south • Complex.ofRealCLM
  have h0 : HasFDerivAt (fun y : ℝ => (y : ℂ) * bookSphereRateInPoleChart south) L t :=
    (Complex.ofRealCLM.hasFDerivAt (x := t)).mul_const (bookSphereRateInPoleChart south)
  have h1 : HasFDerivAt (bookSpherePoleCharacter south) (bookSpherePoleCharacter south t • L) t :=
    h0.cexp
  have hEval : (bookSpherePoleCharacter south t • L) (1 : ℝ) =
      bookSpherePoleCharacter south t * bookSphereRateInPoleChart south := by
    simp [L]
  rw [← hEval]
  exact h1.hasDerivAt

/-- The true phase in the already existing geometric unit circle. -/
def bookSpherePeriodPhase (t : ℝ) : BookUnitPhase :=
  bookPhasePoint (bookSpherePoleCharacter false t) (by
    change ‖Complex.exp ((t : ℂ) * bookSpherePeriodRate)‖ = 1
    have he : (t : ℂ) * bookSpherePeriodRate = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
      unfold bookSpherePeriodRate
      push_cast
      ring
    rw [he]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t))

/-- The actual unit-period real lift of the residual rotation on the
same round sphere. It rotates the complex horizontal readout. -/
def bookSphereRealRotation (t : ℝ) (p : BookRoundSphere) : BookRoundSphere :=
  bookSpherePoint ((bookSpherePeriodPhase t).val * bookSphereHorizontal p) (bookSphereHeight p) (by
    rw [Complex.normSq_mul,bookPhase_normSq,one_mul]
    exact bookSphere_coordinates_energy p)

@[simp] theorem bookSphereRealRotation_horizontal (t : ℝ) (p : BookRoundSphere) :
    bookSphereHorizontal (bookSphereRealRotation t p) =
      bookSpherePoleCharacter false t * bookSphereHorizontal p :=
  bookSpherePoint_horizontal _ _ _

@[simp] theorem bookSphereRealRotation_height (t : ℝ) (p : BookRoundSphere) :
    bookSphereHeight (bookSphereRealRotation t p) = bookSphereHeight p := rfl

theorem bookSphereRealRotation_zero (p : BookRoundSphere) : bookSphereRealRotation 0 p = p := by
  apply bookSpherePoint_eq_of_coordinates
  · rw [bookSphereRealRotation_horizontal,bookSpherePoleCharacter_zero,one_mul]
  · exact bookSphereRealRotation_height 0 p

theorem bookSphereRealRotation_add (t u : ℝ) (p : BookRoundSphere) :
    bookSphereRealRotation (t+u) p = bookSphereRealRotation t (bookSphereRealRotation u p) := by
  apply bookSpherePoint_eq_of_coordinates
  · simp only [bookSphereRealRotation_horizontal,bookSpherePoleCharacter_add,mul_assoc]
  · simp only [bookSphereRealRotation_height]

theorem bookSphereRealRotation_one (p : BookRoundSphere) : bookSphereRealRotation 1 p = p := by
  apply bookSpherePoint_eq_of_coordinates
  · rw [bookSphereRealRotation_horizontal,bookSphereNorthCharacter_one,one_mul]
  · exact bookSphereRealRotation_height 1 p

theorem bookSphereRealRotation_periodic (p : BookRoundSphere) :
    Function.Periodic (fun t => bookSphereRealRotation t p) 1 := by
  intro t
  change bookSphereRealRotation (t+1) p = bookSphereRealRotation t p
  rw [bookSphereRealRotation_add,bookSphereRealRotation_one]

/-- The rotation is glued to the literal residual representative
(1, exp(2πit)) on the author's diagonal w level through the same H. -/
theorem bookSphereRealRotation_original_w (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorDiagonalSphereHomeomorph
      (bookAuthorOrbitProjection (bookAuthorResidualRotation (bookSpherePeriodPhase t) w)) =
      bookSphereRealRotation t (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) := by
  rw [bookAuthorDiagonalSphereHomeomorph_on_original,bookAuthorDiagonalSphereHomeomorph_on_original]
  apply bookSpherePoint_eq_of_coordinates
  · rw [bookSphereRealRotation_horizontal]
    exact (bookAuthorResidualRotation_sphere (bookSpherePeriodPhase t) w).1
  · rw [bookSphereRealRotation_height]
    exact (bookAuthorResidualRotation_sphere (bookSpherePeriodPhase t) w).2

theorem bookSphereRealRotation_north (t : ℝ) (p : BookRoundSphere) :
    bookNorthSphereChart (bookSphereRealRotation t p) =
      bookSpherePoleCharacter false t * bookNorthSphereChart p := by
  rw [bookNorthSphereChart_apply,bookNorthSphereChart_apply,bookSphereRealRotation_horizontal,
    bookSphereRealRotation_height,mul_div_assoc]

theorem bookSphereRealRotation_south (t : ℝ) (p : BookRoundSphere) :
    bookSouthSphereChart (bookSphereRealRotation t p) =
      bookSpherePoleCharacter true t * bookSouthSphereChart p := by
  rw [bookSouthSphereChart_apply,bookSouthSphereChart_apply,bookSphereRealRotation_horizontal,
    bookSphereRealRotation_height,map_mul,← bookSphereSouthCharacter_conj,mul_div_assoc]

theorem bookSphereRealRotation_north_domain (t : ℝ) (p : BookRoundSphere) :
    bookSphereRealRotation t p ∈ bookNorthSphereChart.source ↔ p ∈ bookNorthSphereChart.source := by
  rw [bookNorthSphereChart_source]
  change -1 < bookSphereHeight (bookSphereRealRotation t p) ↔ -1 < bookSphereHeight p
  rw [bookSphereRealRotation_height]

theorem bookSphereRealRotation_south_domain (t : ℝ) (p : BookRoundSphere) :
    bookSphereRealRotation t p ∈ bookSouthSphereChart.source ↔ p ∈ bookSouthSphereChart.source := by
  rw [bookSouthSphereChart_source]
  change bookSphereHeight (bookSphereRealRotation t p) < 1 ↔ bookSphereHeight p < 1
  rw [bookSphereRealRotation_height]

#print axioms bookSphereNorthCharacter_one
#print axioms bookSphereSouthCharacter_conj
#print axioms bookSpherePoleCharacter_contDiff
#print axioms bookSpherePoleCharacter_hasDerivAt
#print axioms bookSpherePeriodPhase
#print axioms bookSphereRealRotation_zero
#print axioms bookSphereRealRotation_add
#print axioms bookSphereRealRotation_periodic
#print axioms bookSphereRealRotation_original_w
#print axioms bookSphereRealRotation_north
#print axioms bookSphereRealRotation_south
end CannasHarness.Chapter29LiteralBookSpherePeriodRotation
