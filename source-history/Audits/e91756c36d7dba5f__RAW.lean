import CannasHarness.HW23ActualBookMovingHorizontalTop

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "N" => Module.finrank ℝ E

theorem raw_book_moving_no_nonfixed_points_in_degree_zero (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (hdim : N = 0) :
    IsEmpty (hw23ActualBookMovingOpen h) := hw23ActualBookMoving_empty_of_finrank_zero h hdim

theorem raw_book_moving_any_horizontal_top_vanishes (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (a : formDegree IM (hw23ActualBookMovingOpen h) (invariantForms IM (hw23ActualBookMovingOpen h)) N)
    (hi : actualCartanContraction (hw23ActualBookMovingOpen h)
      (hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h)) a.val = 0) :
    a = 0 := hw23ActualBookMoving_horizontalTop_zero h a hi

theorem raw_book_moving_horizontal_tuples_kill_actual_top (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (n : ℕ) (hdim : N = n+1)
    (a : formDegree IM (hw23ActualBookMovingOpen h) (invariantForms IM (hw23ActualBookMovingOpen h)) (n+1))
    (hor : ∀ (p : hw23ActualBookMovingOpen h) (v : Fin (n+1) → E) (i : Fin (n+1)),
      v i = circleOrbitField IM (hw23ActualBookMovingOpen h) p →
      evaluateExteriorTuple (n+1) v (a.val.val p) = 0) : a = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext p
  change a.val.val p = 0
  let x : E := circleOrbitField IM (hw23ActualBookMovingOpen h) p
  apply hw23ExteriorTop_zero_of_insert_nonzero (E:=E) hdim x
    (hw23ActualBookMoving_ownOrbitField_ne_zero h p) _ (a.property p)
  have hf := fibreInsert_degree (evalVector (E:=E) x) (a.property p)
  rw [Nat.add_sub_cancel] at hf
  apply evaluateExteriorTuple_separates modelFrame modelCoframe modelCoframe_resolution
    hf (Submodule.zero_mem _)
  intro u
  have hk := hor p (Fin.cons x u) 0 (Fin.cons_zero _ _)
  simpa only [evaluateExteriorTuple,Fin.tail_cons,Fin.cons_zero,
    ← evaluateExteriorTupleLinear_apply,map_zero] using hk

#print axioms raw_book_moving_no_nonfixed_points_in_degree_zero
#print axioms raw_book_moving_any_horizontal_top_vanishes
#print axioms raw_book_moving_horizontal_tuples_kill_actual_top
end CannasHarness.HW23
