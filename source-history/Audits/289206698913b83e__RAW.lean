import CannasHarness.HW23ActualBookMovingRestrictOrdinaryD

/-! The original open inclusion acts by its derivative, not by reverting
to a subsystem with freely supplied versions of ordinary d or contraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "Forms" => invariantForms IM M

omit [FiniteDimensional ℝ E] in
theorem raw_book_moving_literal_restriction_intertwines_insert
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (a : Forms) :
    let U := hw23ActualBookMovingOpen h
    let i : U → M := Subtype.val
    let P := hw23ActualExteriorPullback (E:=E) (F:=E) i
    P (actualCartanContraction M (hw23StockCircle_time_smooth h) a).val =
      (actualCartanContraction U
        (hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h))
        (hw23ActualBookMovingRestrictForms h a)).val :=
  congrArg Subtype.val (hw23ActualBookMovingRestrictForms_insertion h a)

theorem raw_book_moving_literal_restriction_intertwines_ordinary_d
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    {n : ℕ} (a : Forms) (ha : a ∈ formDegree IM M Forms n) :
    let U := hw23ActualBookMovingOpen h
    let i : U → M := Subtype.val
    let P := hw23ActualExteriorPullback (E:=E) (F:=E) i
    P (actualCartanOrdinary M (hw23StockCircle_time_smooth h) a).val =
      (actualCartanOrdinary U
        (hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h))
        (hw23ActualBookMovingRestrictForms h a)).val :=
  congrArg Subtype.val (hw23ActualBookMovingRestrictForms_ordinaryD h a ha)

#print axioms raw_book_moving_literal_restriction_intertwines_insert
#print axioms raw_book_moving_literal_restriction_intertwines_ordinary_d
end CannasHarness.HW23
