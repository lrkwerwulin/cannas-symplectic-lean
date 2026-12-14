import CannasHarness.HW20ActualRowQuotientSplit
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Genuine identity-centered native product jet of HW20(1). The checked
physical product derivative is transported through the injective native
row inclusion, on the same atlas and the exact translated open chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 675000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowQuotientProductJet

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceJet
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "R" => Matrix ι κ ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IR" => (𝓘(ℝ,R))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}
local notation "H" => ActualRowHorizontal A
local notation "IT" => (𝓘(ℝ,H × N))

/-- The original translated action×slice chart at the actual unitary
identity, on the same actual horizontal and unitary window. -/
def actualRowIdentitySliceChart (w : ActualRowSaturatedSliceWindow A d e) :
    OpenPartialHomeomorph (H × N) Z :=
  actualRowSaturatedSliceTranslatedChart A d e w 1

theorem actualRowIdentitySliceChart_zero_source (w : ActualRowSaturatedSliceWindow A d e) :
    0 ∈ (actualRowIdentitySliceChart w).source := by
  rw [actualRowIdentitySliceChart,actualRowSaturatedSliceTranslatedChart_source]
  exact ⟨w.zero_horizontal,w.zero_unitary⟩

theorem actualRowIdentitySliceChart_center (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowIdentitySliceChart w 0 = A := by
  change actualRowSaturatedSliceTranslatedChart A d e w 1 0 = A
  rw [actualRowSaturatedSliceTranslatedChart_apply A d e w 1 0
    (actualRowIdentitySliceChart_zero_source w)]
  change actualUnitaryRowMultiply (1 * (actualUnitaryIdentityChart ι).symm 0)
    (actualRowGaugeSliceParameter A d 0) = A
  rw [one_mul,actualUnitaryIdentityChart_symm_zero,actualRowGaugeSliceParameter_center,
    actualUnitaryOrbit_one]

theorem actualRowIdentitySliceChart_smoothAt (w : ActualRowSaturatedSliceWindow A d e) :
    ContMDiffAt IT IM ∞ (actualRowIdentitySliceChart w : H × N → Z) 0 :=
  (actualRowSaturatedSliceTranslatedChart_smooth A d e w 1).contMDiffAt
    ((actualRowIdentitySliceChart w).open_source.mem_nhds (actualRowIdentitySliceChart_zero_source w))

private theorem actualRowIdentitySliceChart_val (w : ActualRowSaturatedSliceWindow A d e)
    (p : H × N) (hp : p ∈ (actualRowIdentitySliceChart w).source) :
    (actualRowIdentitySliceChart w p).val = actualRowActionSliceMatrix A d p := by
  have hp' := hp
  rw [actualRowIdentitySliceChart,actualRowSaturatedSliceTranslatedChart_source] at hp'
  have hProd := w.product_source hp'
  rw [actualRowActionSliceProduct_source] at hProd
  have hDom := (e.source_inside hProd).1
  have hT : actualRowIdentitySliceChart w p = actualRowActionSlice A d p := by
    rw [actualRowIdentitySliceChart,actualRowSaturatedSliceTranslatedChart_apply A d e w 1 p hp,
      one_mul,actualRowActionSlice]
  rw [hT,actualRowActionSliceMatrix_val A d p hDom]

/-- The actual native product differential at the actual identity row
is the inverse of the already verified orbit-horizontal split. -/
theorem actualRowIdentitySliceChart_mfderiv (w : ActualRowSaturatedSliceWindow A d e) :
    mfderiv IT IM (actualRowIdentitySliceChart w : H × N → Z) 0 =
      (actualRowOrbitSplit A).symm.toContinuousLinearMap := by
  let T := actualRowIdentitySliceChart w
  let K := (actualRowOrbitSplit A).symm.toContinuousLinearMap
  let I := actualRowInclusionDifferential A
  have hA : T 0 = A := actualRowIdentitySliceChart_center w
  have hT : MDifferentiableAt IT IM T 0 :=
    (actualRowIdentitySliceChart_smoothAt w).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt IM IR (Subtype.val : Z → R) (T 0) := by
    rw [hA]
    exact (actualRowInclusion_hasMFDerivAt A).mdifferentiableAt
  have hEq : (Subtype.val : Z → R) ∘ T =ᶠ[𝓝 (0 : H × N)] actualRowActionSliceMatrix A d := by
    filter_upwards [T.open_source.mem_nhds (actualRowIdentitySliceChart_zero_source w)] with p hp
    exact actualRowIdentitySliceChart_val w p hp
  have hRaw : mfderiv IT IR ((Subtype.val : Z → R) ∘ T) 0 = I.comp K := by
    rw [mfderiv_eq_fderiv]
    exact ((actualRowActionSliceMatrix_jet A d).congr_of_eventuallyEq hEq).fderiv
  have hComp := mfderiv_comp (0 : H × N) hI hT
  rw [hA] at hComp
  change mfderiv IT IR ((Subtype.val : Z → R) ∘ T) 0 =
    I.comp (mfderiv IT IM T 0) at hComp
  have he := hComp.symm.trans hRaw
  apply ContinuousLinearMap.ext
  intro p
  apply actualRowInclusionDifferential_injective A
  exact congrArg (fun D : H × N →L[ℝ] R ↦ D p) he

#print axioms actualRowIdentitySliceChart_zero_source
#print axioms actualRowIdentitySliceChart_center
#print axioms actualRowIdentitySliceChart_smoothAt
#print axioms actualRowIdentitySliceChart_mfderiv
end CannasHarness.Smooth.HW20ActualRowQuotientProductJet
