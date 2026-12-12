import CannasHarness.Chapter28ActualClosedConvexRadialPotential
import CannasHarness.Chapter28ActualGaugeCornerExteriorClosure

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module ContinuousAlternatingMap
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualGeneratingPotentialAngleRead
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
open CannasHarness.Chapter28ActualClosedConvexRadialPotential

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Dɢ" => CircleProductModel N
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Y" => ActualMixedMomentCoordinates J

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- The dual column of the *native* period-one marked basis,
not the coordinate on an auxiliary Euclidean torus. -/
def actualStockNativeMomentDualColumn (R:Basis (I⊕J) ℝ (N→ℝ)) (i:I⊕J) : V :=
  ((actualBookMarkedNativeBasis R).coord i).toContinuousLinearMap

omit [DecidableEq I] in
theorem actualStockNativeMomentDualColumn_angle
    (R:Basis (I⊕J) ℝ (N→ℝ)) (i:I⊕J) (a:Uᵃ) :
    actualStockNativeMomentDualColumn R i (actualStockMarkedAngleTangent R a)=a i := by
  classical
  rw [actualStockMarkedAngleTangent_pair]
  rw [Finset.sum_eq_single i]
  · have h : actualStockNativeMomentDualColumn R i (actualBookMarkedNativeBasis R i)=1 := by
      change (actualBookMarkedNativeBasis R).repr (actualBookMarkedNativeBasis R i) i=1
      rw [Basis.repr_self]
      simp
    rw [h,mul_one]
  · intro j _ hj
    have h : actualStockNativeMomentDualColumn R i (actualBookMarkedNativeBasis R j)=0 := by
      change (actualBookMarkedNativeBasis R).repr (actualBookMarkedNativeBasis R j) i=0
      rw [Basis.repr_self]
      simp [Ne.symm hj]
    rw [h,mul_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- Recover the actual angle coefficients from a generating covector.
The input vectors for df are the true signed images of the dual
period columns under the *physical* linear moment coordinates. -/
def actualStockGaugePotentialSlope (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) :
    (Y S→L[ℝ]ℝ)→L[ℝ]Uᵃ :=
  ContinuousLinearMap.pi fun i↦ContinuousLinearMap.apply ℝ ℝ
    (actualStockMixedMomentEncodeLinear S R (actualStockNativeMomentDualColumn R i))

@[simp] theorem actualStockGaugePotentialSlope_apply
    (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (d:Y S→L[ℝ]ℝ) (i:I⊕J) :
    actualStockGaugePotentialSlope S R d i=
      d (actualStockMixedMomentEncodeLinear S R (actualStockNativeMomentDualColumn R i)) := rfl

/-- Genuine recovery of all active/free period-one coordinates.
The sign in the physical deficits is automatically incorporated
by the actual affine differential and its proven inverse. -/
theorem actualStockGaugePotentialSlope_ofForm
    (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (a:Uᵃ) :
    actualStockGaugePotentialSlope S R (actualRadialOneFormCovector (actualStockGaugeAngleFormOperator S R a))=a := by
  funext i
  rw [actualStockGaugePotentialSlope_apply,actualRadialOneFormCovector_apply,
    actualStockGaugeAngleFormOperator_apply]
  change actualStockMixedMomentReadLinear S R
    (actualStockMixedMomentEncodeLinear S R (actualStockNativeMomentDualColumn R i))
    (actualStockMarkedAngleTangent R a)=a i
  rw [actualStockMixedMomentReadLinear_leftInverse,actualStockNativeMomentDualColumn_angle]

#print axioms actualStockNativeMomentDualColumn_angle
#print axioms actualStockGaugePotentialSlope_ofForm
end CannasHarness.Chapter28ActualGeneratingPotentialAngleRead
