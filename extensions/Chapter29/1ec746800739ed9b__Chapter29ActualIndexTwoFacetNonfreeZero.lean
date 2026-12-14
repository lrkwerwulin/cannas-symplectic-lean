import CannasHarness.Chapter29ActualIndexTwoFacetRealIndependence
import Mathlib.GroupTheory.GroupAction.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29ActualIndexTwoFacetNonfreeZero
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualIndexTwoFacetTriangle
open CannasHarness.Chapter29ActualIndexTwoFacetRealIndependence

local notation "A" => trianglePresentation
local notation "Kernel" => (facetPhaseNormal A).ker

def triangleLabelEquiv : Fin 3 ≃ ↥(trianglePresentation.indices) where
  toFun i := ⟨i,Finset.mem_univ i⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

def triangleZeroCoordinates (i : ↥(trianglePresentation.indices)) : ℂ :=
  tripleFn 0 1 0 i.val

def triangleIndexTwoCovector : Physical := trianglePoint 0 (1/2)

theorem triangleIndexTwo_exact_physical_graph :
    facetFeasibleCovectorGraph A triangleZeroCoordinates triangleIndexTwoCovector := by
  refine ⟨(trianglePoint_mem 0 (1/2)).mpr (by norm_num),?_⟩
  intro i
  change Complex.normSq (tripleFn 0 1 0 i.val) =
    2 * (triangleBounds i.val - trianglePoint 0 (1/2) (realRow (triangleRows i.val)))
  generalize i.val = j
  fin_cases j <;> norm_num [trianglePoint_eval_row,tripleFn,triangleBounds]

def triangleActualZero : facetLevel A :=
  ⟨triangleZeroCoordinates,
    facetFeasibleGraph_native_zero A triangleZeroCoordinates triangleIndexTwoCovector
      triangleIndexTwo_exact_physical_graph⟩

def triangleIndexTwoPhase (i : ↥(trianglePresentation.indices)) : Circle :=
  tripleFn (-1) 1 (-1) i.val

theorem triangleIndexTwoPhase_actual_kernel :
    facetPhaseNormal A triangleIndexTwoPhase = 1 := by
  funext k
  change (∏ i : ↥(trianglePresentation.indices), triangleIndexTwoPhase i ^ triangleRows i.val k) = (1 : Circle)
  rw [← triangleLabelEquiv.prod_comp,Fin.prod_univ_three]
  apply Circle.coe_injective
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  fin_cases k <;>
    norm_num [triangleIndexTwoPhase,triangleLabelEquiv,triangleRows,tripleFn,pairFn,Circle.coe_mul,
      Circle.coe_zpow,Circle.coe_one,Circle.coe_neg,h20,h21]

def triangleActualKernelPhase : Kernel :=
  ⟨triangleIndexTwoPhase,triangleIndexTwoPhase_actual_kernel⟩

theorem triangleActualKernelPhase_ne_one : triangleActualKernelPhase ≠ 1 := by
  intro h
  have h0 := congrFun (congrArg Subtype.val h) (triangleLabelEquiv 0)
  change (-1 : Circle) = 1 at h0
  exact Circle.neg_ne_self (1 : Circle) h0

theorem triangleActualKernelPhase_fixes_zero :
    facetLevelRotation A triangleActualKernelPhase.val triangleActualZero = triangleActualZero := by
  apply Subtype.ext
  funext i
  change ((tripleFn (-1) 1 (-1) i.val : Circle) : ℂ) * tripleFn 0 1 0 i.val = tripleFn 0 1 0 i.val
  generalize i.val = j
  fin_cases j <;> norm_num [tripleFn,Circle.coe_one,Circle.coe_neg]

/-- True compact primitive finite-H input and full real vertex
active independence are not enough for freeness of the very same
literal original zero-level monomial kernel action. -/
theorem triangle_real_independent_but_not_free :
    letI := facetKernelAction A
    IsCompact triangleCarrier ∧ FacetVertexActiveIndependent A ∧ ¬ IsCancelSMul Kernel (facetLevel A) := by
  letI := facetKernelAction A
  refine ⟨triangleCarrier_compact,triangle_true_vertices_real_independent,?_⟩
  intro h
  letI := h
  exact triangleActualKernelPhase_ne_one (IsCancelSMul.eq_one_of_smul
    (show triangleActualKernelPhase • triangleActualZero = triangleActualZero from triangleActualKernelPhase_fixes_zero))

#print axioms triangleIndexTwo_exact_physical_graph
#print axioms triangleIndexTwoPhase_actual_kernel
#print axioms triangleActualKernelPhase_ne_one
#print axioms triangleActualKernelPhase_fixes_zero
#print axioms triangle_real_independent_but_not_free
end CannasHarness.Chapter29ActualIndexTwoFacetNonfreeZero
