import CannasHarness.Chapter28ActualStockMomentGlobalSupport
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Function Module
open scoped ContDiff
namespace CannasHarness.RawActualStockMomentGermSupport
open CannasHarness.Chapter28ActualMomentGermControlsSupport

local notation "I" => Fin 1
local notation "E" => ((I⊕I)→ℝ)
local notation "B" => (E→L[ℝ]ℝ)
local notation "a" => (Sum.inl (0:I):I⊕I)
local notation "f" => (Sum.inr (0:I):I⊕I)
def rawMomentSupportBasis : Basis (I⊕I) ℝ E := Pi.basisFun ℝ (I⊕I)
def rawMomentActiveTest : B→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (rawMomentSupportBasis a)
def rawMomentFreeTest : B→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (rawMomentSupportBasis f)

def rawActualBoundedRectangle : Set B :=
  rawMomentActiveTest ⁻¹' Icc (-1:ℝ) 0 ∩ rawMomentFreeTest ⁻¹' Icc (-1:ℝ) 1

def rawActualTestWindow : Set B :=
  rawMomentActiveTest ⁻¹' Ioi (-1:ℝ) ∩ rawMomentFreeTest ⁻¹' Ioo (-1:ℝ) 1

/-- Literal bounded moment rectangle with an active edge and a genuine
free direction at the chosen center. The theorem checks the global
support signs and excludes nonzero free coefficients. -/
theorem rawActualBoundedRectangleSupport (v:E) :
    (∀ p∈rawActualBoundedRectangle,p v≤0) ↔ v f=0 ∧ 0≤v a := by
  have hP : Convex ℝ rawActualBoundedRectangle :=
    ((convex_Icc (-1:ℝ) (0:ℝ)).is_linear_preimage rawMomentActiveTest.toLinearMap.isLinear).inter
    ((convex_Icc (-1:ℝ) (1:ℝ)).is_linear_preimage rawMomentFreeTest.toLinearMap.isLinear)
  have hc : (0:B)∈rawActualBoundedRectangle := by
    change rawMomentActiveTest 0∈Icc (-1:ℝ) 0∧rawMomentFreeTest 0∈Icc (-1:ℝ) 1
    norm_num [map_zero]
  have hO : IsOpen rawActualTestWindow :=
    (isOpen_Ioi.preimage rawMomentActiveTest.continuous).inter (isOpen_Ioo.preimage rawMomentFreeTest.continuous)
  have h0 : (0:B)∈rawActualTestWindow := by
    change rawMomentActiveTest 0∈Ioi (-1:ℝ)∧rawMomentFreeTest 0∈Ioo (-1:ℝ) 1
    norm_num [map_zero]
  have hg (u:B) (hu:u∈rawActualTestWindow) :
      (0:B)+u∈rawActualBoundedRectangle ↔ ∀i:I,u (rawMomentSupportBasis (Sum.inl i))≤0 := by
    rw [zero_add]
    constructor
    · intro h i
      rw [show i=0 from Subsingleton.elim _ _]
      exact h.1.2
    · intro h
      exact ⟨⟨hu.1.le,h 0⟩,⟨hu.2.1.le,hu.2.2.le⟩⟩
  have h := actualMomentGlobalSupport_iff_signedGermCoordinates rawMomentSupportBasis rawActualBoundedRectangle
    0 hP hc rawActualTestWindow hO h0 hg v
  simp only [_root_.zero_apply,rawMomentSupportBasis,Pi.basisFun_repr] at h
  exact h.trans ⟨fun u↦⟨u.1 0,u.2 0⟩,fun u↦⟨fun j↦(Subsingleton.elim 0 j) ▸ u.1,fun i↦(Subsingleton.elim 0 i) ▸ u.2⟩⟩

#print axioms rawActualBoundedRectangleSupport
end CannasHarness.RawActualStockMomentGermSupport
