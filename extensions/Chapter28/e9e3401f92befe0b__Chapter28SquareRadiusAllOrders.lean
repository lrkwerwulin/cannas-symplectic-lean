import CannasHarness.Chapter28SquaredRadiusBoundaryDerivative
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28SquareRadiusAllOrders
open CannasHarness.Chapter28EvenAxisDerivativeData
open CannasHarness.Chapter28SquaredRadiusInteriorDerivative
open CannasHarness.Chapter28SquaredRadiusBoundaryDerivative

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
local notation "W" => U×ˢIoo (-r) r
local notation "D" => squaredAxisHalfWindow U r

include hU hr in
/-- Simultaneous induction in the codomain proves every finite order,
including the boundary, using an even smooth signed-radius model for
the actual derivative. No smooth square-root at zero is assumed. -/
theorem evenAxisSquareDescend_contDiffOn_nat (k : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f : X×ℝ→V) (_hf : ContDiffOn ℝ ∞ f W)
      (_hEven : ∀z∈W,f (axisReflect X z)=f z),
      ContDiffOn ℝ (k:ℕ∞ω) (evenAxisSquareDescend f) D := by
  induction k with
  | zero =>
    intro V _ _ _ f hf _
    exact contDiffOn_zero.mpr (evenAxisSquareDescend_continuousOn f U r hf hr)
  | succ k ih =>
    intro V _ _ _ f hf hEven
    have hD : UniqueDiffOn ℝ D := hU.uniqueDiffOn.prod (uniqueDiffOn_Ico 0 (r^2))
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hD).mpr
    refine ⟨(by simp),evaluatedSquaredAxisDerivative f,?_,?_⟩
    · exact ih (squaredAxisDerivativeModel f) (squaredAxisDerivativeModel_contDiffOn f U hU r hf)
        (squaredAxisDerivativeModel_even f U hU r hf hEven hr)
    · exact evenAxisSquareDescend_hasFDerivWithinAt f U hU r hf hEven hr

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

include hU hr in
/-- Genuine joint smoothness in the squared-radius variable on the
literal half-window, including radius zero. The conclusion is smooth
*within* the closed-sided window, not a chosen two-sided extension. -/
theorem evenAxisSquareDescend_contDiffOn (f : X×ℝ→V) (hf : ContDiffOn ℝ ∞ f W)
    (hEven : ∀z∈W,f (axisReflect X z)=f z) :
    ContDiffOn ℝ ∞ (evenAxisSquareDescend f) D :=
  contDiffOn_infty.mpr (fun k↦evenAxisSquareDescend_contDiffOn_nat U hU r hr k f hf hEven)
end CannasHarness.Chapter28SquareRadiusAllOrders
