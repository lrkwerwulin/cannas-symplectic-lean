import CannasHarness.Chapter11HoferNativeBishopSameAffineInteriorC2

/-! Ordered native coordinate differentiation; the final applied
ordinary derivative is the head of the word. No interchange of
mixed partials or cross-boundary regularity is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16500000
set_option synthInstance.maxHeartbeats 1030000
noncomputable section
open Set Filter Metric Function Topology
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
abbrev NativeBishopCRAxis := Fin 2
abbrev NativeBishopCRWord := List NativeBishopCRAxis

def nativeBishopCRWordDirection (d : NativeBishopCRAxis) : P :=
  if d=0 then domainS else domainT

@[simp] theorem native_bishop_CR_word_direction_zero :
    nativeBishopCRWordDirection 0=domainS := by simp [nativeBishopCRWordDirection]
@[simp] theorem native_bishop_CR_word_direction_one :
    nativeBishopCRWordDirection 1=domainT := by simp [nativeBishopCRWordDirection]

theorem native_bishop_CR_word_direction_cases (d : NativeBishopCRAxis) :
    nativeBishopCRWordDirection d=domainS ∨ nativeBishopCRWordDirection d=domainT := by
  unfold nativeBishopCRWordDirection
  split <;> simp only [true_or,or_true]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopCRWordJet (f : P→F) : NativeBishopCRWord→P→F
  | [] => f
  | d::w => nativeBishopCRJet (nativeBishopCRWordJet f w) (nativeBishopCRWordDirection d)

theorem native_bishop_CR_word_jet_smooth_on
    (f : P→F) {U : Set P} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (w : NativeBishopCRWord) :
    ContDiffOn ℝ ∞ (nativeBishopCRWordJet f w) U := by
  induction w with
  | nil => exact hf
  | cons d w hw => exact native_bishop_actual_CR_jet_smoothOn hU hw (nativeBishopCRWordDirection d)

theorem native_bishop_CR_word_jet_smooth_at
    (f : P→F) (x : P) (hf : ContDiffAt ℝ ∞ f x) (w : NativeBishopCRWord) :
    ContDiffAt ℝ ∞ (nativeBishopCRWordJet f w) x := by
  induction w with
  | nil => exact hf
  | cons d w hw =>
    change ContDiffAt ℝ ∞ (fun z=>fderiv ℝ (nativeBishopCRWordJet f w) z (nativeBishopCRWordDirection d)) x
    exact (ContinuousLinearMap.apply ℝ F (nativeBishopCRWordDirection d)).contDiff.contDiffAt.comp x
      (hw.fderiv_right (m:=∞) (by simp))

#print axioms native_bishop_CR_word_direction_cases
#print axioms native_bishop_CR_word_jet_smooth_on
#print axioms native_bishop_CR_word_jet_smooth_at
end CannasHarness.Smooth.Ch11HoferNativeBubble
