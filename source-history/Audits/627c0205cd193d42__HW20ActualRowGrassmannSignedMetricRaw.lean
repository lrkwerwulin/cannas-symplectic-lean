import CannasHarness.HW20ActualRowGrassmannSignedMetricSmooth

/-! Standalone audit exposing the literal unchanged ω and original
native quotient chart derivative and the sign of the fundamental form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannSignedMetricRaw

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ
open CannasHarness.Smooth.HW20ActualRowGrassmannSignedMetric
open CannasHarness.Smooth.HW20ActualRowGrassmannSignedMetricSmooth

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IW" => (𝓘(ℝ,W))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

theorem literal_metric_and_fundamental (q : Q) (u v : W) :
    actualRowIntrinsicSignedMetric q u v =
        -(actualRowQuotientPointwiseTwoForm q ![u,actualRowIntrinsicJ q v]) ∧
    actualRowIntrinsicSignedMetric q (actualRowIntrinsicJ q u) v =
        -(actualRowQuotientPointwiseTwoForm q ![u,v]) ∧
    (u ≠ 0 → 0 < actualRowIntrinsicSignedMetric q u u) :=
  ⟨actualRowIntrinsicSignedMetric_eval q u v,actualRowIntrinsicSignedMetric_fundamental q u v,
    actualRowIntrinsicSignedMetric_pos q u⟩

theorem literal_original_metric_coefficient_smooth (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ atlas W Q) :
    ContDiffOn ℝ ∞ (fun x : W ↦
      let D : W →L[ℝ] W := mfderiv IW IW (B.symm : W → Q) x
      (((actualRowIntrinsicSignedMetric (B.symm x)).comp D).flip.comp D).flip) B.target :=
  actualRowIntrinsicSignedMetric_nativeAtlas_smooth B hB

#print axioms literal_metric_and_fundamental
#print axioms literal_original_metric_coefficient_smooth
end CannasHarness.Smooth.HW20ActualRowGrassmannSignedMetricRaw
