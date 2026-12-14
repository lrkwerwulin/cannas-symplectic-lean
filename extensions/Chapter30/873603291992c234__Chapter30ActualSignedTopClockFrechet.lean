import CannasHarness.Chapter30ActualReferenceTopTensorExpansion
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Genuine derivative in all clock variables at once. Its
linear map and its continuity are assembled explicitly in the norm
of continuous alternating tensors. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 410000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function
open scoped BigOperators

variable {J H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}
local notation "Y" => (J → ℝ)
local notation "A₂" => (H [⋀^Fin 2]→L[ℝ] ℝ)
local notation "TopA" => (H [⋀^BookTopPairSlots n]→L[ℝ] ℝ)

/-- Actual derivative of an individual signed clock weight.
The constant label has zero derivative; the other labels are
negative coordinate projection maps. -/
def bookActualTopClockWeightDerivative : Option J → (Y →L[ℝ] ℝ)
  | none => 0
  | some j => -(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) j)

theorem book_actual_top_clock_weight_hasFDerivAt [Fintype J] (x : Y) (j : Option J) :
    HasFDerivAt (fun z : Y => bookTopClockWeight z j) (bookActualTopClockWeightDerivative j) x := by
  cases j with
  | none =>
    exact hasFDerivAt_const (c:=(1:ℝ)) x
  | some i =>
    exact (bookActualTopClockWeightDerivative (some i)).hasFDerivAt

variable [Fintype J]

/-- The true mixed normalized exterior polynomial, at tensor level. -/
def bookActualSignedTopClockTensor (B : Option J → A₂) (x : Y) : TopA :=
  ∑ f : Fin n → Option J, (∏ i, bookTopClockWeight x (f i)) •
    bookActualMixedNormalizedTopExterior (fun i => B (f i))

/-- Fully bundled derivative into the space of normalized alternating
tensors. Each product derivative omits the differentiated slot and
uses its actual signed coordinate derivative there. -/
def bookActualSignedTopClockDerivative (B : Option J → A₂) (x : Y) : Y →L[ℝ] TopA :=
  ∑ f : Fin n → Option J, ∑ i : Fin n,
    (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, bookTopClockWeight x (f j)) •
      (bookActualTopClockWeightDerivative (f i)).smulRight
        (bookActualMixedNormalizedTopExterior (fun j => B (f j)))

theorem book_actual_signed_top_clock_hasFDerivAt (B : Option J → A₂) (x : Y) :
    HasFDerivAt (bookActualSignedTopClockTensor (n:=n) B)
      (bookActualSignedTopClockDerivative (n:=n) B x) x := by
  classical
  unfold bookActualSignedTopClockTensor bookActualSignedTopClockDerivative
  apply HasFDerivAt.fun_sum
  intro f _
  let T : TopA := bookActualMixedNormalizedTopExterior (fun i => B (f i))
  let a (i : Fin n) := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, bookTopClockWeight x (f j)
  let d (i : Fin n) := bookActualTopClockWeightDerivative (f i)
  have hp : HasFDerivAt (fun z : Y => ∏ i : Fin n, bookTopClockWeight z (f i))
      (∑ i, a i • d i) x :=
    HasFDerivAt.finsetProd (u:=Finset.univ) (g:=fun i : Fin n => fun z : Y => bookTopClockWeight z (f i))
      (g':=d) (fun i _ => book_actual_top_clock_weight_hasFDerivAt x (f i))
  have h : (∑ i, a i • (d i).smulRight T) = (∑ i, a i • d i).smulRight T := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [sum_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,Finset.sum_smul,smul_smul,smul_eq_mul]
  change HasFDerivAt (fun z : Y => (∏ i : Fin n, bookTopClockWeight z (f i)) • T)
    (∑ i, a i • (d i).smulRight T) x
  rw [h]
  exact hp.smul_const T

/-- Continuity of the actual derivative as a map of bounded linear
operators, not only continuity of individual directional evaluations. -/
theorem book_actual_signed_top_clock_derivative_continuous (B : Option J → A₂) :
    Continuous (bookActualSignedTopClockDerivative (n:=n) B) := by
  classical
  letI : SeminormedAddCommGroup (Y →L[ℝ] TopA) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (Y →L[ℝ] TopA) := ContinuousLinearMap.toNormedSpace
  unfold bookActualSignedTopClockDerivative
  apply continuous_finsetSum _ _
  intro f _
  apply continuous_finsetSum _ _
  intro i _
  apply Continuous.smul _ continuous_const
  apply continuous_finsetProd _ _
  intro j _
  cases f j with
  | none =>
    simp only [bookTopClockWeight]
    exact continuous_const
  | some k =>
    simp only [bookTopClockWeight]
    exact (continuous_apply k).neg

end Cannas.ActualBookNearbyFree
