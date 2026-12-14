import CannasHarness.HW20ActualRowGrassmannIntrinsicJForm

/-! Audit the actual differential in a canonical chart and the
intrinsic signs without a different quotient or a new metric. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise Manifold

namespace CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJRaw

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJForm

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "V" => Matrix (ActualRowComplementIndex ι κ) ι ℂ
local notation "IW" => (𝓘(ℝ,W))
local notation "IV" => (𝓘(ℝ,V))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

theorem literal_tangent_chart_J (s : ActualRowColumnAtlasSpec ι κ) (q : Q)
    (hq : q ∈ (actualRowColumnGraphChart s).source) (u : W) :
    let D : W →L[ℝ] V := mfderiv IW IV (actualRowColumnGraphChart s : Q → V) q
    D (actualRowIntrinsicJ q u) = Complex.I • D u := by
  rw [actualRowIntrinsicJ_eq_chart s hq]
  exact actualColumnChartTangent_J s hq u

theorem literal_intrinsic_original_form_and_phase (q : Q) (u v : W) :
    actualRowIntrinsicJ q (actualRowIntrinsicJ q u) = -u ∧
      actualRowQuotientPointwiseTwoForm q ![actualRowIntrinsicJ q u,actualRowIntrinsicJ q v] =
        actualRowQuotientPointwiseTwoForm q ![u,v] ∧
      (u ≠ 0 → actualRowQuotientPointwiseTwoForm q ![u,actualRowIntrinsicJ q u] < 0) ∧
      (u ≠ 0 → 0 < (-actualRowQuotientPointwiseTwoForm q) ![u,actualRowIntrinsicJ q u]) :=
  ⟨actualRowIntrinsicJ_sq q u,actualRowQuotientForm_intrinsicJ_invariant q u v,
    actualRowQuotientForm_intrinsicJ_phase_neg q u,actualRowQuotientNegForm_intrinsicJ_phase_pos q u⟩

#print axioms literal_tangent_chart_J
#print axioms literal_intrinsic_original_form_and_phase
end CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJRaw
