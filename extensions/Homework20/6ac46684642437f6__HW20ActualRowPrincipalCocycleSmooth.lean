import CannasHarness.HW20ActualRowPrincipalCocycle
import CannasHarness.HW20ActualRowRelativeMatrix
import CannasHarness.HW20ActualUnitaryPointwiseInitial

/-! Actual smooth overlap of the original whole-group charts, using
the literal relative matrix of the two actual physical sections. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

noncomputable section
open Function Set Topology Bundle
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowPrincipalCocycleSmooth

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowPrincipalProduct
open CannasHarness.Smooth.HW20ActualRowRelativeMatrix
open CannasHarness.Smooth.HW20ActualUnitaryPointwiseInitial
open CannasHarness.Smooth.HW20ActualRowPrincipalCocycle

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Cspec" => ActualRowOrbitChartSpec ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IN" => (𝓘(ℝ,N))
local notation "IQ" => (𝓘(ℝ,E))
local notation "IR" => (𝓘(ℝ,R))
local notation "IS" => (𝓘(ℝ,S))
local notation "IQG" => (ModelWithCorners.prod IQ IN)
local notation "IGG" => (ModelWithCorners.prod IN IN)
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ
local instance unitaryCharted : ChartedSpace N G := actualUnitaryGramChartedSpace ι
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

/-- True multiplication on the already installed native unitary Gram
charts. This is not an assumed Lie-group operation for this atlas. -/
theorem actualRowUnitaryGram_mul_smooth :
    ContMDiff IGG IN ∞ (fun p : G × G ↦ p.1 * p.2) := by
  intro p
  apply actualUnitary_contMDiffAt_of_ambient IGG _ p
  have h₁ : ContMDiff IGG IS ∞ (fun y : G × G ↦ y.1.val) :=
    actualUnitaryMatrix_inclusion_smooth.comp contMDiff_fst
  have h₂ : ContMDiff IGG IS ∞ (fun y : G × G ↦ y.2.val) :=
    actualUnitaryMatrix_inclusion_smooth.comp contMDiff_snd
  exact (((actualAmbientLeftRowMultiply_smooth (ι := ι) (κ := ι)).contMDiff).comp
    (h₁.prodMk_space h₂)) p

theorem actualRowPrincipalCommonBase_open (a b : Cspec) :
    IsOpen (actualRowPrincipalCommonBase a b) :=
  (actualRowQuotientFixedChart a.2.2.2).open_source.inter
    (actualRowQuotientFixedChart b.2.2.2).open_source

/-- True smooth section-to-section unitary switch on the entire
labeled overlap, independently of forward trivialization smoothness. -/
theorem actualRowPrincipalSwitch_smooth (a b : Cspec) :
    ContMDiffOn IQ IN ∞ (actualRowPrincipalSwitch a b) (actualRowPrincipalCommonBase a b) := by
  let U := actualRowPrincipalCommonBase a b
  let A := actualRowQuotientLocalSection a.2.2.2
  let B := actualRowQuotientLocalSection b.2.2.2
  have hI : ContMDiff IM IR ∞ (Subtype.val : Z → R) :=
    actualRowLevel_inclusion_smooth ι κ
  have hA : ContMDiffOn IQ IR ∞ (fun q ↦ (A q).val) U :=
    hI.comp_contMDiffOn ((actualRowQuotientLocalSection_smooth a.2.2.2).mono inter_subset_left)
  have hB : ContMDiffOn IQ IR ∞ (fun q ↦ (B q).val) U :=
    hI.comp_contMDiffOn ((actualRowQuotientLocalSection_smooth b.2.2.2).mono inter_subset_right)
  have hR : ContMDiff 𝓘(ℝ,R × R) IS ∞ (fun p : R × R ↦ p.1 * p.2ᴴ) :=
    (actualRowRelativeMatrix_smooth (ι := ι) (κ := κ)).contMDiff
  apply actualUnitary_contMDiffOn_of_ambient IQ _ U (actualRowPrincipalCommonBase_open a b)
  exact (hR.comp_contMDiffOn (hA.prodMk_space hB)).congr
    (fun q hq ↦ actualRowPrincipalSwitch_val a b q hq.1 hq.2)

/-- The genuine pair of stock charts has a jointly C∞ transition
on the whole overlap times the whole stock fiber group. -/
theorem actualRowPrincipalSwitch_chart_smooth (a b : Cspec) :
    ContMDiffOn IQG IQG ∞
      (fun p : Q × G ↦ actualRowPrincipalTrivialization b.2.2.2
        ((actualRowPrincipalTrivialization a.2.2.2).toOpenPartialHomeomorph.symm p))
      (actualRowPrincipalCommonBase a b ×ˢ (univ : Set G)) := by
  let T := actualRowPrincipalCommonBase a b ×ˢ (univ : Set G)
  have hS : ContMDiffOn IQG IN ∞ (fun p : Q × G ↦ actualRowPrincipalSwitch a b p.1) T :=
    (actualRowPrincipalSwitch_smooth a b).comp contMDiff_fst.contMDiffOn fun _ hp ↦ hp.1
  have hP : ContMDiffOn IQG IGG ∞ (fun p : Q × G ↦ (p.2,actualRowPrincipalSwitch a b p.1)) T :=
    contMDiff_snd.contMDiffOn.prodMk hS
  have hF : ContMDiffOn IQG IN ∞ (fun p : Q × G ↦ p.2 * actualRowPrincipalSwitch a b p.1) T :=
    (actualRowUnitaryGram_mul_smooth (ι := ι)).comp_contMDiffOn hP
  exact (contMDiff_fst.contMDiffOn.prodMk hF).congr
    (fun p hp ↦ actualRowPrincipalSwitch_chart a b p.1 p.2 hp.1.1 hp.1.2)

theorem actualRowPrincipalSwitch_coordChange_smooth (a b : Cspec) :
    ContMDiffOn IQG IN ∞
      (fun p : Q × G ↦ (actualRowPrincipalTrivialization a.2.2.2).coordChange
        (actualRowPrincipalTrivialization b.2.2.2) p.1 p.2)
      (actualRowPrincipalCommonBase a b ×ˢ (univ : Set G)) :=
  contMDiff_snd.comp_contMDiffOn (actualRowPrincipalSwitch_chart_smooth a b)

#print axioms actualRowUnitaryGram_mul_smooth
#print axioms actualRowPrincipalSwitch_smooth
#print axioms actualRowPrincipalSwitch_chart_smooth
#print axioms actualRowPrincipalSwitch_coordChange_smooth
end CannasHarness.Smooth.HW20ActualRowPrincipalCocycleSmooth
