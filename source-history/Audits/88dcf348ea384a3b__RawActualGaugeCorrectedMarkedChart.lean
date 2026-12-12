import CannasHarness.Chapter28ActualGaugeCorrectedMarkedChart
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set
open scoped Manifold ContDiff
open CannasHarness.Chapter28ActualNativeChartPrecomposition
namespace RawActualGaugeCorrectedMarkedChart

local notation "I" => 𝓘(ℝ,ℝ)
def interval : Set ℝ := Ioo 0 10

def actualNativeIntervalID : PartialDiffeomorph I I ℝ ℝ ∞ :=
  let h : IsOpen interval := isOpen_Ioo
  let e := OpenPartialHomeomorph.ofSet interval h
  ⟨e.toPartialEquiv,e.open_source,e.open_target,contMDiff_id.contMDiffOn,contMDiff_id.contMDiffOn⟩

def actualRealShift : Diffeomorph I I ℝ ℝ ∞ where
  toEquiv := Equiv.addRight 2
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

def actualTranslatedChart :=
  actualNativeChartPrecompose actualRealShift actualNativeIntervalID

/-- A true partial chart, not a full-source equivalence: the
new source differs, the target is exactly the original restricted
interval, and the genuine native chart value is evaluated. -/
theorem actual_native_precomposition_non_full_source :
    (-1:ℝ)∈actualTranslatedChart.source ∧ (9:ℝ)∉actualTranslatedChart.source ∧
    actualTranslatedChart.target=interval ∧ actualTranslatedChart 6=8 := by
  have hSource :
      actualTranslatedChart.source=actualRealShift ⁻¹' actualNativeIntervalID.source :=
    actualNativeChartPrecompose_source actualRealShift actualNativeIntervalID
  have hTarget : actualTranslatedChart.target=interval :=
    actualNativeChartPrecompose_target actualRealShift actualNativeIntervalID
  have hOriginal : actualNativeIntervalID.source=interval := rfl
  have hValue (x:ℝ) : actualRealShift x=x+2 := rfl
  refine ⟨?_,?_,hTarget,?_⟩
  · rw [hSource,hOriginal]
    change actualRealShift (-1:ℝ)∈interval
    rw [hValue,interval,Set.mem_Ioo]
    norm_num
  · rw [hSource,hOriginal]
    change actualRealShift (9:ℝ)∉interval
    rw [hValue,interval,Set.mem_Ioo]
    norm_num
  · change (6:ℝ)+2=8
    norm_num

end RawActualGaugeCorrectedMarkedChart

#print axioms CannasHarness.Chapter28ActualNativeChartPrecomposition.actualNativeChartPrecompose_source
#print axioms CannasHarness.Chapter28ActualNativeChartPrecomposition.actualNativeChartPrecompose_target
#print axioms CannasHarness.Chapter28ActualNativeChartPrecomposition.actualNativeChartPrecompose_mfderiv
#print axioms CannasHarness.Chapter28ActualNativeChartPrecomposition.actualNativeChartPrecompose_tensor
#print axioms CannasHarness.Chapter28ActualGaugeCorrectedMarkedChart.exists_actualGaugeCorrectedMarkedChart
#print axioms RawActualGaugeCorrectedMarkedChart.actual_native_precomposition_non_full_source

