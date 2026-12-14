import CannasHarness.HW20ActualRowQuotientSplit

/-! Expose actual smoothness of the literal stock class map and actual
split-surjectivity of its native differential on the same manifolds. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Audit.HW20ActualRowQuotientSplit

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientProjection
open CannasHarness.Smooth.HW20ActualRowQuotientSplit

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)}
local notation "E" => Matrix ι (Fin (Fintype.card κ - Fintype.card ι)) ℂ
local notation "M" => ActualRowFixedModel ι κ

theorem raw_HW20_actual_stock_class_map_smooth :
    letI := actualRowOrbitMulAction ι κ
    letI := actualRowLevelChartedSpace ι κ
    letI := actualRowOrbitChartedSpace ι κ
    ContMDiff (𝓘(ℝ,M)) (𝓘(ℝ,E)) ∞
      (@Quotient.mk' Z (MulAction.orbitRel (Matrix.unitaryGroup ι ℂ) Z)) :=
  actualRowQuotientProject_smooth

theorem raw_HW20_actual_stock_class_map_differential_split (A : Z) :
    letI := actualRowOrbitMulAction ι κ
    letI := actualRowLevelChartedSpace ι κ
    letI := actualRowOrbitChartedSpace ι κ
    ∃ K : E →L[ℝ] M, (mfderiv (𝓘(ℝ,M)) (𝓘(ℝ,E))
      (@Quotient.mk' Z (MulAction.orbitRel (Matrix.unitaryGroup ι ℂ) Z)) A).comp K =
      ContinuousLinearMap.id ℝ E :=
  actualRowQuotientDifferential_split A

#print axioms raw_HW20_actual_stock_class_map_smooth
#print axioms raw_HW20_actual_stock_class_map_differential_split
end CannasHarness.Audit.HW20ActualRowQuotientSplit
