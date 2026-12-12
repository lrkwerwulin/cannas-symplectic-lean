import CannasHarness.Chapter28FiniteSquaredRadiusDerivative
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28FiniteSquaredRadiusAllOrders
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel
open CannasHarness.Chapter28FiniteSquaredRadiusDerivative

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
local notation "Y" => RadiusProduct ι X
local notation "W" => finiteSignedRadiusBox (ι:=ι) U r
local notation "D" => finiteHalfSquaredRadiusBox (ι:=ι) U r

include hU hr in
/-- Simultaneous induction on regularity and the complete normed target.
The previous within derivative is the actual e.g. corner derivative,
not an iterated open-domain assertion with already squared parameters. -/
theorem finiteBoxSqrtDescend_contDiffOn_nat (k : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f : Y→V) (_hf : ContDiffOn ℝ ∞ f W)
      (_hEven : ∀j z,z∈W → f (radiusBoxFlip X j z)=f z),
      ContDiffOn ℝ (k:ℕ∞ω) (finiteBoxSqrtDescend f) D := by
  induction k with
  | zero =>
    intro V _ _ _ f hf _
    exact contDiffOn_zero.mpr (finiteBoxSqrtDescend_continuousOn f U r hf hr)
  | succ k ih =>
    intro V _ _ _ f hf hEven
    have hD : UniqueDiffOn ℝ D := finiteHalfSquaredRadiusBox_uniqueDiffOn U hU r hr
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hD).mpr
    refine ⟨by simp,finiteBoxDescentDerivative f,?_,?_⟩
    · exact ih (finiteBoxDerivativeModel f) (finiteBoxDerivativeModel_contDiffOn f U hU r hf)
        (finiteBoxDerivativeModel_even f U hU r hf hEven)
    · exact finiteBoxSqrtDescend_hasFDerivWithinAt f U hU r hf hEven hr

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

include hU hr in
/-- Joint all-orders squared-radius smoothness, incl intersections
where arbitrarily many of the original finite coordinates vanish. -/
theorem finiteBoxSqrtDescend_contDiffOn (f : Y→V) (hf : ContDiffOn ℝ ∞ f W)
    (hEven : ∀j z,z∈W → f (radiusBoxFlip X j z)=f z) :
    ContDiffOn ℝ ∞ (finiteBoxSqrtDescend f) D :=
  contDiffOn_infty.mpr (fun k ↦ finiteBoxSqrtDescend_contDiffOn_nat U hU r hr k f hf hEven)
end CannasHarness.Chapter28FiniteSquaredRadiusAllOrders
