import CannasHarness.HW20ActualRowPrincipalCocycleSmooth

/-! Independent literal audit of true stock overlap, transfer order and
native joint smoothness on the full actual common fiber window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Topology Bundle
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowPrincipalCocycleRaw

open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowPrincipalProduct
open CannasHarness.Smooth.HW20ActualRowPrincipalCocycle
open CannasHarness.Smooth.HW20ActualRowPrincipalCocycleSmooth

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Cspec" => ActualRowOrbitChartSpec ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IN" => (𝓘(ℝ,N))
local notation "IQ" => (𝓘(ℝ,E))
local notation "IQG" => (ModelWithCorners.prod IQ IN)
local instance unitaryCharted : ChartedSpace N G := actualUnitaryGramChartedSpace ι
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

theorem literal_actual_triple_transfer (a b c : Cspec) (q : Q) (g : G)
    (ha : q ∈ (actualRowQuotientFixedChart a.2.2.2).source)
    (hb : q ∈ (actualRowQuotientFixedChart b.2.2.2).source)
    (hc : q ∈ (actualRowQuotientFixedChart c.2.2.2).source) :
    (actualRowPrincipalTrivialization a.2.2.2).coordChange
        (actualRowPrincipalTrivialization c.2.2.2) q g =
      (g * actualRowPrincipalSwitch a b q) * actualRowPrincipalSwitch b c q := by
  rw [actualRowPrincipalSwitch_coordChange a c q g ha hc,mul_assoc,
    actualRowPrincipalSwitch_cocycle a b c q ha hb hc]

theorem literal_stock_full_overlap_smooth (a b : Cspec) :
    ContMDiffOn IQG IN ∞
      (fun p : Q × G ↦ (actualRowPrincipalTrivialization b.2.2.2
        ((actualRowPrincipalTrivialization a.2.2.2).toOpenPartialHomeomorph.symm p)).2)
      (((actualRowQuotientFixedChart a.2.2.2).source ∩
        (actualRowQuotientFixedChart b.2.2.2).source) ×ˢ (univ : Set G)) :=
  actualRowPrincipalSwitch_coordChange_smooth a b

#print axioms literal_actual_triple_transfer
#print axioms literal_stock_full_overlap_smooth
end CannasHarness.Smooth.HW20ActualRowPrincipalCocycleRaw
