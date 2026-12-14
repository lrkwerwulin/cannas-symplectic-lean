import CannasHarness.Chapter30ActualSignedTopClockFrechet

/-! The actual operator derivative of the signed top clock
derivative. The curried bilinear map differentiates two distinct
slots of the same normalized tensor polynomial. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 480000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function
open scoped BigOperators

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}
local notation "Y" => (J → ℝ)
local notation "A₂" => (H [⋀^Fin 2]→L[ℝ] ℝ)
local notation "TopA" => (H [⋀^BookTopPairSlots n]→L[ℝ] ℝ)

-- Pin the ordinary normed operator instances at both nested levels.
local instance bookTopClockHessianFirstOperatorGroup :
    NormedAddCommGroup (Y →L[ℝ] TopA) := ContinuousLinearMap.toNormedAddCommGroup
local instance bookTopClockHessianFirstOperatorScalar :
    NormedSpace ℝ (Y →L[ℝ] TopA) := ContinuousLinearMap.toNormedSpace
local instance bookTopClockHessianSecondOperatorGroup :
    NormedAddCommGroup (Y →L[ℝ] (Y →L[ℝ] TopA)) := ContinuousLinearMap.toNormedAddCommGroup
local instance bookTopClockHessianSecondOperatorScalar :
    NormedSpace ℝ (Y →L[ℝ] (Y →L[ℝ] TopA)) := ContinuousLinearMap.toNormedSpace

/-- The literal continuous bilinear Hessian, in curried form.
The inner clock velocity acts at the first removed slot i,
and the outer velocity acts at the second removed slot j.
The second sum is over univ.erase i, so the two slots are distinct. -/
def bookActualSignedTopClockHessian (B : Option J → A₂) (x : Y) :
    Y →L[ℝ] (Y →L[ℝ] TopA) :=
  ∑ f : Fin n → Option J, ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
    (∏ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, bookTopClockWeight x (f k)) •
      (bookActualTopClockWeightDerivative (f j)).smulRight
        ((bookActualTopClockWeightDerivative (f i)).smulRight
          (bookActualMixedNormalizedTopExterior (fun k => B (f k))))

/-- Full norm derivative of the first derivative operator, not
a separate scalar formula or a mixed directional limit. -/
theorem book_actual_signed_top_clock_derivative_hasFDerivAt (B : Option J → A₂) (x : Y) :
    HasFDerivAt (bookActualSignedTopClockDerivative (n:=n) B)
      (bookActualSignedTopClockHessian (n:=n) B x) x := by
  classical
  unfold bookActualSignedTopClockDerivative bookActualSignedTopClockHessian
  apply HasFDerivAt.fun_sum
  intro f _
  apply HasFDerivAt.fun_sum
  intro i _
  let S : Finset (Fin n) := Finset.univ.erase i
  let T : Y →L[ℝ] TopA := (bookActualTopClockWeightDerivative (f i)).smulRight
    (bookActualMixedNormalizedTopExterior (fun k => B (f k)))
  let a (j : Fin n) := ∏ k ∈ S.erase j, bookTopClockWeight x (f k)
  let d (j : Fin n) := bookActualTopClockWeightDerivative (f j)
  have hp : HasFDerivAt (fun z : Y => ∏ j ∈ S, bookTopClockWeight z (f j))
      (∑ j ∈ S, a j • d j) x :=
    HasFDerivAt.finsetProd (u:=S) (g:=fun j : Fin n => fun z : Y => bookTopClockWeight z (f j))
      (g':=d) (fun j _ => book_actual_top_clock_weight_hasFDerivAt x (f j))
  have h : (∑ j ∈ S, a j • (d j).smulRight T) =
      (∑ j ∈ S, a j • d j).smulRight T := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      Finset.sum_smul,smul_smul,smul_eq_mul]
  change HasFDerivAt (fun z : Y => (∏ j ∈ S, bookTopClockWeight z (f j)) • T)
    (∑ j ∈ S, a j • (d j).smulRight T) x
  rw [h]
  exact hp.smul_const T

/-- Literal ordered-distinct two-slot formula in the full alternating
tensor codomain, with both clock velocities still arbitrary vectors. -/
theorem book_actual_signed_top_clock_hessian_apply (B : Option J → A₂) (x u v : Y) :
    bookActualSignedTopClockHessian (n:=n) B x u v =
      ∑ f : Fin n → Option J, ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        ((∏ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, bookTopClockWeight x (f k)) *
          bookActualTopClockWeightDerivative (f j) u * bookActualTopClockWeightDerivative (f i) v) •
            bookActualMixedNormalizedTopExterior (fun k => B (f k)) := by
  simp only [bookActualSignedTopClockHessian,sum_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_smul]

/-- Norm-continuity in the entire curried operator space. -/
theorem book_actual_signed_top_clock_hessian_continuous (B : Option J → A₂) :
    Continuous (bookActualSignedTopClockHessian (n:=n) B) := by
  classical
  unfold bookActualSignedTopClockHessian
  apply continuous_finsetSum _ _
  intro f _
  apply continuous_finsetSum _ _
  intro i _
  apply continuous_finsetSum _ _
  intro j _
  apply Continuous.smul _ continuous_const
  apply continuous_finsetProd _ _
  intro k _
  cases f k with
  | none =>
    simp only [bookTopClockWeight]
    exact continuous_const
  | some l =>
    simp only [bookTopClockWeight]
    exact (continuous_apply l).neg

end Cannas.ActualBookNearbyFree
