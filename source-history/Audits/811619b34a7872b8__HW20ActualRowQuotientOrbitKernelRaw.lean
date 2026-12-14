import CannasHarness.HW20ActualRowQuotientOrbitKernel

/-! Literal native derivatives of the original stock quotient map and
of the actual left-unitary orbit map at the actual identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Audit.HW20ActualRowQuotientOrbitKernel

open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientOrbitKernel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)}
local notation "E" => Matrix ι (Fin (Fintype.card κ - Fintype.card ι)) ℂ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "G" => Matrix.unitaryGroup ι ℂ

theorem raw_HW20_actual_row_class_kernel_is_identity_orbit_jet_range (A : Z) :
    letI := actualRowOrbitMulAction ι κ
    letI := actualUnitaryGramChartedSpace ι
    letI := actualRowLevelChartedSpace ι κ
    letI := actualRowOrbitChartedSpace ι κ
    (mfderiv (𝓘(ℝ,M)) (𝓘(ℝ,E))
      (@Quotient.mk' Z (MulAction.orbitRel G Z)) A).ker =
      (mfderiv (𝓘(ℝ,N)) (𝓘(ℝ,M)) (fun u : G ↦ actualUnitaryRowMultiply u A) (1 : G)).range :=
  actualRowQuotientDifferential_ker A

#print axioms raw_HW20_actual_row_class_kernel_is_identity_orbit_jet_range
end CannasHarness.Audit.HW20ActualRowQuotientOrbitKernel
