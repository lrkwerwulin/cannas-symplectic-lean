import CannasHarness.HW23ActualOrdinaryFormDegreeOperators

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2750000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff
namespace CannasHarness.HW23
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Fms" => invariantForms IM M
local notation "Pure" => formDegree IM M Fms

theorem raw_original_form_grade_invariance_and_finite_actual_exterior_sum (a : Fms) :
    (∀ i, hw23ActualFormGrade i a ∈ Pure i) ∧
      (∑ i ∈ Finset.range (Module.finrank ℝ E+1), hw23ActualFormGrade i a) = a :=
  ⟨fun i => hw23ActualFormGrade_mem i a,hw23ActualFormGrade_finite a⟩

theorem raw_original_form_grade_moves_one_slot_under_literal_d_and_insert
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (n : ℕ) (a : Fms) :
    hw23ActualFormGrade (n+1) (actualCartanOrdinary M h a) =
      actualCartanOrdinary M h (hw23ActualFormGrade n a) ∧
    hw23ActualFormGrade n (actualCartanContraction M h a) =
      actualCartanContraction M h (hw23ActualFormGrade (n+1) a) :=
  ⟨hw23ActualFormGrade_ordinaryD h n a,hw23ActualFormGrade_contraction h n a⟩

#print axioms raw_original_form_grade_invariance_and_finite_actual_exterior_sum
#print axioms raw_original_form_grade_moves_one_slot_under_literal_d_and_insert
end CannasHarness.HW23
