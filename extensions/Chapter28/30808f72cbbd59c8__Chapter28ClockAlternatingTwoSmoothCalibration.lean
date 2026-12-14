import CannasHarness.Chapter28ClockOrbitExactDescentBridge
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function ContinuousAlternatingMap
open scoped ContDiff
namespace CannasHarness.Chapter28ClockAlternatingTwoSmoothCalibration
open CannasHarness.Chapter28ClockOrbitExactDescentBridge

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear extension of the exact alternating
two-slot encoding. The half compensates the two uncurry summands,
so there is no factor at all on the signed alternating input. -/
def clockPairingAlternatingTwoL :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  let U : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  (1/2:ℝ) • ((alternatizeUncurryFinCLM (n:=1) ℝ E ℝ).comp
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E [⋀^Fin 1]→L[ℝ] ℝ) U))

variable {E}

/-- Slot order and normalization agree exactly with the prior
pointwise construction, not just up to multiplication by a scalar. -/
theorem clockPairingAlternatingTwoL_eq (β : E →L[ℝ] E →L[ℝ] ℝ) (hAlt : ∀ u, β u u = 0) :
    clockPairingAlternatingTwoL E β = clockPairingAlternatingTwo β hAlt := by
  let U : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let A := clockPairingAlternatingTwo β hAlt
  have h : U.comp β = A.curryLeft := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  change (1/2:ℝ) • alternatizeUncurryFin (U.comp β) = A
  rw [h,alternatizeUncurryFin_curryLeft,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

/-- Genuine operator-norm C∞ of the same alternating encoding
from C∞ curried coefficients on a true set. -/
theorem clockPairingAlternatingTwo_smoothOn
    (β : E → E →L[ℝ] E →L[ℝ] ℝ) (hAlt : ∀ x u, β x u u = 0)
    (U : Set E) (hβ : ContDiffOn ℝ ∞ β U) :
    ContDiffOn ℝ ∞ (fun x => clockPairingAlternatingTwo (β x) (hAlt x)) U := by
  have hC : ContDiff ℝ ∞ (clockPairingAlternatingTwoL E :
      (E →L[ℝ] E →L[ℝ] ℝ) → (E [⋀^Fin 2]→L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (n:=∞) (E:=(E →L[ℝ] E →L[ℝ] ℝ))
      (F:=(E [⋀^Fin 2]→L[ℝ] ℝ)) (clockPairingAlternatingTwoL E)
  exact (hC.comp_contDiffOn hβ).congr fun x _ => (clockPairingAlternatingTwoL_eq (β x) (hAlt x)).symm

#print axioms clockPairingAlternatingTwoL_eq
#print axioms clockPairingAlternatingTwo_smoothOn
end CannasHarness.Chapter28ClockAlternatingTwoSmoothCalibration
