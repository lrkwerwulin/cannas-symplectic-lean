import CannasHarness.HW20ActualRowQuotientAtlas

/-! Literal source-facing and stock truth-type audit for the same
row quotient and its common matrix-model manifold, HW20(1). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Audit.HW20ActualRowQuotientAtlas

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas

variable (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem literal_row_quotient_is_native_smooth :
    letI := actualRowOrbitMulAction ι κ
    letI := actualRowOrbitChartedSpace ι κ
    IsManifold (𝓘(ℝ,Matrix ι (Fin (Fintype.card κ - Fintype.card ι)) ℂ)) ∞
      (MulAction.orbitRel.Quotient (Matrix.unitaryGroup ι ℂ)
        {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)}) :=
  actualRowOrbit_isManifold ι κ

theorem same_actual_quotient_map (A : ActualRowZero ι κ) :
    letI := actualRowOrbitMulAction ι κ
    actualRowOrbitProject A =
      @Quotient.mk' (ActualRowZero ι κ) (MulAction.orbitRel (Matrix.unitaryGroup ι ℂ)
        (ActualRowZero ι κ)) A :=
  rfl

#print axioms literal_row_quotient_is_native_smooth
#print axioms same_actual_quotient_map
end CannasHarness.Audit.HW20ActualRowQuotientAtlas
