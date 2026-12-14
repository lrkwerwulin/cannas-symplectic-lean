import CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2050000
noncomputable section

open Set Function Topology ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- Opposite-slot norm squares give globally defined weights, without
dividing by a pivot or taking a square root near the poles. -/
def bookAuthorFullHorizontalWeight (z : C2) (j : Fin 2) : ℝ :=
  if j = 0 then (-Real.pi/2)*Complex.normSq (z 1) else
    (Real.pi/2)*Complex.normSq (z 0)

theorem bookAuthorFullHorizontalWeight_zero (z : C2) :
    bookAuthorFullHorizontalWeight z 0 = (-Real.pi/2)*Complex.normSq (z 1) := rfl

theorem bookAuthorFullHorizontalWeight_one (z : C2) :
    bookAuthorFullHorizontalWeight z 1 = (Real.pi/2)*Complex.normSq (z 0) := by
  simp [bookAuthorFullHorizontalWeight]

def bookAuthorFullHorizontalAmbient (t : ℝ) (z : C2) : C2 :=
  fun j => P (bookAuthorFullHorizontalWeight z j*t) * z j

theorem bookAuthorFullHorizontalAmbient_normSq (t : ℝ) (z : C2) (j : Fin 2) :
    Complex.normSq (bookAuthorFullHorizontalAmbient t z j) = Complex.normSq (z j) := by
  rw [bookAuthorFullHorizontalAmbient,Complex.normSq_mul,bookPhase_normSq,one_mul]

theorem bookAuthorFullHorizontalAmbient_weights (t : ℝ) (z : C2) (j : Fin 2) :
    bookAuthorFullHorizontalWeight (bookAuthorFullHorizontalAmbient t z) j = bookAuthorFullHorizontalWeight z j := by
  simp only [bookAuthorFullHorizontalWeight,bookAuthorFullHorizontalAmbient_normSq]

/-- Actual horizontal candidate on the identical original zero level.
It is defined even at a vanishing pivot. -/
def bookAuthorFullHorizontalAct (t : ℝ) (w : BookAuthorIntervalLevel) : BookAuthorIntervalLevel :=
  ⟨bookAuthorFullHorizontalAmbient t w.val,(bookAuthorLevel_iff_energy _).mpr (by
    rw [bookAuthorFullHorizontalAmbient_normSq,bookAuthorFullHorizontalAmbient_normSq]
    exact bookAuthorLevel_energy w)⟩

theorem bookAuthorFullHorizontalAct_eval (t : ℝ) (w : BookAuthorIntervalLevel) (j : Fin 2) :
    (bookAuthorFullHorizontalAct t w).val j =
      P (bookAuthorFullHorizontalWeight w.val j*t)*w.val j := rfl

theorem bookAuthorFullHorizontalAct_zero (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct 0 w = w := by
  apply Subtype.ext
  funext j
  rw [bookAuthorFullHorizontalAct_eval,mul_zero]
  change bookSpherePoleCharacter false 0 * w.val j = w.val j
  rw [bookSpherePoleCharacter_zero,one_mul]

theorem bookAuthorFullHorizontalAct_add (s t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct (s+t) w =
      bookAuthorFullHorizontalAct s (bookAuthorFullHorizontalAct t w) := by
  apply Subtype.ext
  funext j
  rw [bookAuthorFullHorizontalAct_eval,bookAuthorFullHorizontalAct_eval,
    show (bookAuthorFullHorizontalAct t w).val = bookAuthorFullHorizontalAmbient t w.val from rfl,
    bookAuthorFullHorizontalAmbient_weights,mul_add,phaseClock_add,bookAuthorFullHorizontalAmbient,mul_assoc]

/-- The additive action laws are for the original carrier, not a chart
model or an assumed integration object. -/
@[implicit_reducible]
def bookAuthorFullHorizontalAddAction : AddAction ℝ BookAuthorIntervalLevel where
  vadd := bookAuthorFullHorizontalAct
  zero_vadd := bookAuthorFullHorizontalAct_zero
  add_vadd := bookAuthorFullHorizontalAct_add

theorem bookAuthorFullHorizontalAct_height (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorLevelHeight (bookAuthorFullHorizontalAct t w) = bookAuthorLevelHeight w := by
  unfold bookAuthorLevelHeight
  rw [show (bookAuthorFullHorizontalAct t w).val = bookAuthorFullHorizontalAmbient t w.val from rfl,
    bookAuthorFullHorizontalAmbient_normSq]

/-- Completeness of the motion is compatible with the actual common
diagonal phase, not just with the base rotation. -/
theorem bookAuthorFullHorizontalAct_commutes_diagonal (t : ℝ) (a : BookUnitPhase)
    (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct t (bookAuthorNativeDiagonalAct a w) =
      bookAuthorNativeDiagonalAct a (bookAuthorFullHorizontalAct t w) := by
  apply Subtype.ext
  funext j
  have hN (i : Fin 2) : Complex.normSq (a.val*w.val i) = Complex.normSq (w.val i) := by
    rw [Complex.normSq_mul,bookPhase_normSq,one_mul]
  have hW : bookAuthorFullHorizontalWeight (a.val • w.val) j = bookAuthorFullHorizontalWeight w.val j := by
    change (if j = 0 then (-Real.pi/2)*Complex.normSq (a.val*w.val 1) else
      (Real.pi/2)*Complex.normSq (a.val*w.val 0)) = _
    rw [hN,hN]
    rfl
  change P (bookAuthorFullHorizontalWeight (a.val • w.val) j*t) * (a.val*w.val j) =
    a.val * (P (bookAuthorFullHorizontalWeight w.val j*t) * w.val j)
  rw [hW]
  ring

#print axioms bookAuthorFullHorizontalAmbient_normSq
#print axioms bookAuthorFullHorizontalAmbient_weights
#print axioms bookAuthorFullHorizontalAct
#print axioms bookAuthorFullHorizontalAct_eval
#print axioms bookAuthorFullHorizontalAct_zero
#print axioms bookAuthorFullHorizontalAct_add
#print axioms bookAuthorFullHorizontalAddAction
#print axioms bookAuthorFullHorizontalAct_height
#print axioms bookAuthorFullHorizontalAct_commutes_diagonal
end CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
