import CannasHarness.Chapter29ActualIndexTwoFacetTriangle
import CannasHarness.Chapter29ActualFacetVertexActiveIndependence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29ActualIndexTwoFacetRealIndependence
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualIndexTwoFacetTriangle

theorem triangle_has_inactive_label (q : Physical) :
    ∃ j : Fin 3, q (realRow (triangleRows j)) ≠ triangleBounds j := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [← trianglePoint_covers_covectors q] at h0 h1 h2
  norm_num [trianglePoint_eval_row,triangleBounds,tripleFn] at h0 h1
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [trianglePoint_eval_row,triangleBounds,tripleFn,if_neg h20,if_neg h21] at h2
  linarith

def triangleRealTest (i k : Fin 3) : Physical :=
  if i = 0 then if k = 1 then trianglePoint (-2) 1 else trianglePoint (-1) 0
  else if i = 1 then if k = 0 then trianglePoint 2 (-1) else trianglePoint 0 (-1)
  else if k = 0 then trianglePoint 1 0 else trianglePoint 0 1

theorem triangleRealTest_hit (i k : Fin 3) (hik : i ≠ k) :
    triangleRealTest i k (realRow (triangleRows i)) ≠ 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [triangleRealTest,trianglePoint_eval_row,tripleFn] at *

theorem triangleRealTest_miss (i k j : Fin 3) (hik : i ≠ k) (hji : j ≠ i) (hjk : j ≠ k) :
    triangleRealTest i k (realRow (triangleRows j)) = 0 := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;>
    norm_num [triangleRealTest,trianglePoint_eval_row,tripleFn] at *

/-- The actual active family at every triangle covector is real
linearly independent, in particular at every true extreme vertex. -/
theorem triangle_all_active_real_independent (q : Physical) :
    LinearIndependent ℝ (fun i : facetPhysicalActive trianglePresentation q ↦
      realRow (trianglePresentation.rows i.val.val)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  obtain ⟨k,hk⟩ := triangle_has_inactive_label q
  have hik : i.val.val ≠ k := fun h ↦ hk (h ▸ i.property)
  let d := triangleRealTest i.val.val k
  change (∑ j : facetPhysicalActive trianglePresentation q, f j • realRow (triangleRows j.val.val)) = 0 at hf
  have h : (∑ j : facetPhysicalActive trianglePresentation q,
      f j * d (realRow (triangleRows j.val.val))) = 0 := by
    simpa only [map_sum,map_zero,map_smul,smul_eq_mul] using congrArg d hf
  rw [Finset.sum_eq_single i] at h
  · exact (mul_eq_zero.mp h).resolve_right (triangleRealTest_hit i.val.val k hik)
  · intro j _ hji
    have hji' : j.val.val ≠ i.val.val := fun e ↦ hji (Subtype.ext (Subtype.ext e))
    have hjk : j.val.val ≠ k := fun e ↦ hk (e ▸ j.property)
    rw [show d (realRow (triangleRows j.val.val)) = 0 from
      triangleRealTest_miss i.val.val k j.val.val hik hji' hjk,mul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_univ i))

theorem triangle_true_vertices_real_independent :
    FacetVertexActiveIndependent trianglePresentation :=
  fun q _ ↦ triangle_all_active_real_independent q

#print axioms triangle_has_inactive_label
#print axioms triangle_all_active_real_independent
#print axioms triangle_true_vertices_real_independent
end CannasHarness.Chapter29ActualIndexTwoFacetRealIndependence
