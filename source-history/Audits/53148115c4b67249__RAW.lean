import CannasHarness.HW23ActualBookRankZeroFixedScalars

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
noncomputable section
open Set Topology TopologicalSpace Manifold ExteriorAlgebra Bundle
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "Fms" => invariantForms IM M

theorem raw_book_rank_zero_compact_whole_fixed [CompactSpace M]
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (hdim : Module.finrank ℝ E = 0) :
    (DiscreteTopology M) ∧ Finite M ∧ MulAction.fixedPoints Circle M = univ :=
  ⟨hw23ActualBookRankZero_chart_discrete (E:=E) hdim,
   hw23ActualBookRankZero_compact_finite (E:=E) hdim,hw23ActualBookRankZero_fixed_all h hdim⟩

theorem raw_book_rank_zero_literal_native_real_function_values
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (hdim : Module.finrank ℝ E = 0) :
    ∃ e : Fms ≃ₗ[ℝ] (M → ℝ),
      ∀ (a : Fms) (p : M), a ∈ formDegree IM M Fms 0 ∧
        algebraMap ℝ _ (e a p) = a.val p :=
  ⟨hw23ActualBookRankZeroScalarEquiv h hdim,fun a p =>
    ⟨hw23ActualBookRankZero_all_ordinary_degree_zero hdim a,
      hw23ActualBookRankZeroScalarEquiv_literal_value h hdim a p⟩⟩

#print axioms raw_book_rank_zero_compact_whole_fixed
#print axioms raw_book_rank_zero_literal_native_real_function_values
end CannasHarness.HW23
