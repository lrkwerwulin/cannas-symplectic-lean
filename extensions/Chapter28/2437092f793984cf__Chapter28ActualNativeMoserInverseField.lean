import CannasHarness.Chapter28ActualNativeComparisonInvariantPencil
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Function ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow

section Linear
variable {E V:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)

local instance moserContractionNorm : NormedAddCommGroup (E→L[ℝ]A₁) := ContinuousLinearMap.toNormedAddCommGroup
local instance moserContractionSpace : NormedSpace ℝ (E→L[ℝ]A₁) := ContinuousLinearMap.toNormedSpace
local instance moserInverseNorm : NormedAddCommGroup (A₁→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
local instance moserInverseSpace : NormedSpace ℝ (A₁→L[ℝ]E) := ContinuousLinearMap.toNormedSpace

/-- The full ambient radical condition gives the genuine inverse
of the contraction between the actual finite-dimensional vector
space and its actual one-form covectors. -/
theorem actualMoserCurryInvertible (A:A₂) (hA:radicalZero A) : A.curryLeft.IsInvertible := by
  let C : E≃L[ℝ]A₁ := actualFiniteSpaceOneFormDualEquiv
  letI : FiniteDimensional ℝ A₁ := FiniteDimensional.of_injective C.symm.toLinearMap C.symm.injective
  let e := A.curryLeft.toLinearMap.linearEquivOfInjective ((radicalZero_iff_curry_injective A).mp hA) C.finrank_eq
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

/-- Genuine inverse-contraction smoothness with no fixed global
extension of either original coefficient map. -/
theorem actualMoserContractionInverse_contDiffOn
    (U:Set V) (P:V→A₂) (α:V→A₁) (hP:ContDiffOn ℝ ∞ P U) (hα:ContDiffOn ℝ ∞ α U)
    (hND:∀x∈U,radicalZero (P x)) :
    ContDiffOn ℝ ∞ (fun x↦(P x).curryLeft.inverse (-α x)) U := by
  let C : A₂→L[ℝ](E→L[ℝ]A₁) := (curryLeftLI (n:=1) (𝕜:=ℝ) (E:=E) (F:=ℝ)).toContinuousLinearMap
  have hC : ContDiffOn ℝ ∞ (fun x↦C (P x)) U := C.contDiff.comp_contDiffOn hP
  intro x hx
  let D : E→L[ℝ]A₁ := C (P x)
  have hInv : D.IsInvertible := actualMoserCurryInvertible (P x) (hND x hx)
  have hInvS : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse D := hInv.contDiffAt_map_inverse
  exact (hInvS.comp_contDiffWithinAt x (hC x hx)).clm_apply ((hα x hx).neg)

end Linear

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)

/-- The literal signed Moser field on the original native
manifold, using its own affine tangent two-form. -/
def actualNativeMoserInverseField (P:ℝ→Form E M 2) (α:Form E M 1) (t:ℝ) (p:M) : E :=
  let A : A₂ := P t p
  let b : A₁ := α p
  A.curryLeft.inverse (-b)

theorem actualNativeMoserInverseField_zero
    (P:ℝ→Form E M 2) (α:Form E M 1) (t:ℝ) (p:M) (h:α p=0) :
    actualNativeMoserInverseField P α t p=0 := by
  let A : A₂ := P t p
  let b : A₁ := α p
  have hb : b=0 := h
  change A.curryLeft.inverse (-b)=0
  rw [hb,neg_zero,_root_.map_zero]

variable [FiniteDimensional ℝ E]

/-- Full contraction holds at each point of the actual open
nondegenerate locus, in the original ambient tangent space. -/
theorem actualNativeMoserInverseField_contraction
    (P:ℝ→Form E M 2) (α:Form E M 1) (t:ℝ) (p:M)
    (hND:actualNativeComparisonPointRadicalZero (P t) p) :
    let A : A₂ := P t p
    let b : A₁ := α p
    A.curryLeft (actualNativeMoserInverseField (E:=E) P α t p)=-b := by
  let A : A₂ := P t p
  let b : A₁ := α p
  exact (actualMoserCurryInvertible A hND).self_apply_inverse (-b)

theorem actualNativeMoserInverseField_contraction_eval
    (P:ℝ→Form E M 2) (α:Form E M 1) (t:ℝ) (p:M)
    (hND:actualNativeComparisonPointRadicalZero (P t) p) (u:E) :
    Form.eval₂ (P t) p (actualNativeMoserInverseField (E:=E) P α t p) u=-Form.eval₁ α p u :=
  congrArg (fun B:A₁↦B ![u]) (actualNativeMoserInverseField_contraction P α t p hND)

end CannasHarness.Chapter28ActualNativeMoserInverseField
