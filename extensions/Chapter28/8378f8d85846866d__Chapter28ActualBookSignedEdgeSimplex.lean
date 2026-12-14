import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Option
import CannasHarness.Chapter28ActualBookCovectorEdgeDuality

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality

variable {n : ℕ}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)

def actualBookPrimitiveOutwardVector (B : Basis K ℤ Z) (i : K) : K → ℝ :=
  actualIntegerVectorCast (actualIntegerOutwardBasis B i)

local notation "e" => actualBookIntegralEdgeCovector
local notation "m" => actualBookPrimitiveOutwardVector

/-- The original covector, not an auxiliary vector, is reconstructed
from its signed readings on the realified primitive outward basis. -/
theorem actualBookSignedEdgeExpansion (B : Basis K ℤ Z) (d : V) :
    (∑ i : K, (-d (m B i)) • e B i) = d := by
  let C := actualIntegerEdgeRealBasis (actualIntegerOutwardBasis B)
  apply ContinuousLinearMap.coe_injective
  apply C.ext
  intro j
  change (∑ i : K, (-d (m B i)) • e B i) (C j) = d (C j)
  have hc : C j = m B j := actualIntegerEdgeRealBasis_value (actualIntegerOutwardBasis B) j
  rw [hc]
  simp only [sum_apply,smul_apply,smul_eq_mul,actualBookPrimitiveOutwardVector,
    actualBookIntegralEdge_outward_pairing]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

def actualBookEdgeSimplexWeight (B : Basis K ℤ Z) (len : K → ℝ) (q x : V) (i : K) : ℝ :=
  -(x-q) (m B i) / len i

local notation "w" => actualBookEdgeSimplexWeight

/-- If the signed coefficients have total weight at most one, the
point lies in the convex hull of the same actual center and actual
edge endpoints. No auxiliary comparison polytope is used. -/
theorem actualBookEdgeSimplex_mem {bookQ : Set V}
    (hQ : Convex ℝ bookQ) (B : Basis K ℤ Z) (len : K → ℝ)
    (hLen : ∀ i, 0 < len i) (q x : V) (hq : q ∈ bookQ)
    (hEnds : ∀ i, q + len i • e B i ∈ bookQ)
    (hW : ∀ i, 0 ≤ w B len q x i) (hSum : (∑ i, w B len q x i) ≤ 1) :
    x ∈ bookQ := by
  let a := w B len q x
  let weight : Option K → ℝ := fun j ↦ j.elim (1 - ∑ i, a i) a
  let u : Option K → V := fun j ↦ j.elim q (fun i ↦ q + len i • e B i)
  have hNonneg : ∀ j ∈ Finset.univ, 0 ≤ weight j := by
    intro j _
    cases j with
    | none => exact sub_nonneg.mpr hSum
    | some i => exact hW i
  have hOne : ∑ j, weight j = 1 := by
    rw [univ_option,Finset.sum_insertNone]
    change (1 - ∑ i, a i) + (∑ i, a i) = 1
    exact sub_add_cancel _ _
  have hPts : ∀ j ∈ Finset.univ, u j ∈ bookQ := by
    intro j _
    cases j with
    | none => exact hq
    | some i => exact hEnds i
  have hIn := hQ.sum_mem hNonneg hOne hPts
  have hEval : (∑ j, weight j • u j) = x := by
    rw [univ_option,Finset.sum_insertNone]
    change (1 - ∑ i, a i) • q + ∑ i, a i • (q + len i • e B i) = x
    simp only [smul_add,smul_smul,Finset.sum_add_distrib]
    rw [←Finset.sum_smul,←add_assoc,←add_smul,sub_add_cancel,one_smul]
    have hMul (i : K) : a i * len i = -(x-q) (m B i) :=
      div_mul_cancel₀ _ (hLen i).ne'
    simp_rw [hMul]
    rw [actualBookSignedEdgeExpansion,add_comm q (x-q),sub_add_cancel]
  exact hEval ▸ hIn

#print axioms actualBookSignedEdgeExpansion
#print axioms actualBookEdgeSimplex_mem
end CannasHarness.Chapter28ActualBookSignedEdgeSimplex
