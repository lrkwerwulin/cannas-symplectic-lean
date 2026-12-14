import CannasHarness.HW20ActualRowPrincipalProduct
import CannasHarness.HW20ActualRowRelativeMatrix
import CannasHarness.HW20ActualUnitaryPointwiseInitial

/-! The original full unitary chart has native C∞ forward map.
Both factors are the already verified original projection and the
literal B·σ(πB)ᴴ matrix lifted by the actual square Gram atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

noncomputable section
open Function Set Topology Bundle
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowPrincipalForward

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientProjection
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowPrincipalProduct
open CannasHarness.Smooth.HW20ActualRowRelativeMatrix
open CannasHarness.Smooth.HW20ActualUnitaryPointwiseInitial

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "G" => (Matrix.unitaryGroup ι ℂ)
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
local notation "π₀" => (actualRowOrbitProject : Z → Q)
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ
local instance unitaryCharted : ChartedSpace N G := actualUnitaryGramChartedSpace ι
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ}
  {d : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) A}
  {e : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) A d}

/-- The actual ambient matrix of the forward group coordinate is C∞
over the whole original preimage, not a small group-identity window. -/
theorem actualRowPrincipalPhase_ambient_smooth
    (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) :
    ContMDiffOn IM IS ∞ (fun B : Z ↦ (actualRowPrincipalPhase w B).val)
      (actualRowPrincipalSource w) := by
  let U := actualRowPrincipalBase w
  let V := actualRowPrincipalSource w
  let σ := actualRowQuotientLocalSection w
  have hπ : ContMDiff IM IQ ∞ π₀ := actualRowQuotientProject_smooth
  have hσ : ContMDiffOn IQ IM ∞ σ U := actualRowQuotientLocalSection_smooth w
  have hσπ : ContMDiffOn IM IM ∞ (fun B : Z ↦ σ (π₀ B)) V :=
    hσ.comp hπ.contMDiffOn (fun _ b ↦ b)
  have hI : ContMDiff IM IR ∞ (Subtype.val : Z → R) :=
    actualRowLevel_inclusion_smooth ι κ
  have hS : ContMDiffOn IM IR ∞ (fun B : Z ↦ (σ (π₀ B)).val) V :=
    hI.comp_contMDiffOn hσπ
  have hPair : ContMDiffOn IM 𝓘(ℝ,R × R) ∞
      (fun B : Z ↦ (B.val,(σ (π₀ B)).val)) V :=
    hI.contMDiffOn.prodMk_space hS
  have ht : ContMDiff 𝓘(ℝ,R × R) IS ∞ (fun p : R × R ↦ p.1 * p.2ᴴ) :=
    (actualRowRelativeMatrix_smooth (ι := ι) (κ := κ)).contMDiff
  exact (ht.comp_contMDiffOn hPair).congr fun B hB ↦ actualRowPrincipalPhase_val w B hB

/-- Genuine native corestriction into the actual unitary Gram atlas. -/
theorem actualRowPrincipalPhase_smooth
    (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) :
    ContMDiffOn IM IN ∞ (actualRowPrincipalPhase w) (actualRowPrincipalSource w) :=
  actualUnitary_contMDiffOn_of_ambient IM (actualRowPrincipalPhase w) _
    ((actualRowQuotientFixedChart w).open_source.preimage
      (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).continuous)
    (actualRowPrincipalPhase_ambient_smooth w)

/-- The very same stock local product has native C∞ forward map, on
its exact original preimage and into the actual product atlas. -/
theorem actualRowPrincipalTrivialization_smooth
    (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) :
    ContMDiffOn IM (ModelWithCorners.prod IQ IN) ∞
      (actualRowPrincipalTrivialization w : Z → Q × G)
      (actualRowPrincipalTrivialization w).source := by
  have hπ : ContMDiff IM IQ ∞ π₀ := actualRowQuotientProject_smooth
  exact hπ.contMDiffOn.prodMk (actualRowPrincipalPhase_smooth w)

/-- Both maps of the stock chart are smooth on their exact true opens.
No new smooth structure on either space or on the fibers is assigned. -/
theorem actualRowPrincipalTrivialization_native_both_directions
    (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) :
    let T := actualRowPrincipalTrivialization w
    ContMDiffOn IM (ModelWithCorners.prod IQ IN) ∞ (T : Z → Q × G) T.source ∧
    ContMDiffOn (ModelWithCorners.prod IQ IN) IM ∞ (T.toOpenPartialHomeomorph.symm : Q × G → Z)
      T.target :=
  ⟨actualRowPrincipalTrivialization_smooth w,actualRowPrincipalReconstruct_smooth w⟩

#print axioms actualRowPrincipalPhase_ambient_smooth
#print axioms actualRowPrincipalPhase_smooth
#print axioms actualRowPrincipalTrivialization_smooth
#print axioms actualRowPrincipalTrivialization_native_both_directions
end CannasHarness.Smooth.HW20ActualRowPrincipalForward
