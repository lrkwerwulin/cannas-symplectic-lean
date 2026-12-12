import CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace RawActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeSignedAffineShear
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts

abbrev P := ℝ×(ℝ×ℝ)
local notation "Iₚ" => 𝓘(ℝ,P)
local instance axes : ChartedSpace P P := prodChartedSpace ℝ ℝ (ℝ×ℝ) (ℝ×ℝ)
def squareTail (w:ℝ) : ℝ := w*w
theorem squareTail_smooth : ContDiff ℝ ∞ squareTail := contDiff_id.mul contDiff_id
def actualSquareShear : Diffeomorph Iₚ Iₚ P P ∞ :=
  actualNativeSignedAffineShear (D:=ℝ) (ContinuousLinearEquiv.refl ℝ ℝ) squareTail squareTail_smooth

theorem raw_actual_square_nonlinear_inverse :
    actualSquareShear (5,17,3)=(5,8,3) ∧ actualSquareShear.symm (5,8,3)=(5,17,3) := by
  constructor
  · rw [actualSquareShear,actualNativeSignedAffineShear_apply]
    norm_num [squareTail]
  · rw [actualSquareShear,actualNativeSignedAffineShear_symm_apply]
    norm_num [squareTail]

def originalHalfChart : PartialDiffeomorph Iₚ Iₚ P P ∞ where
  __ := OpenPartialHomeomorph.ofSet {x:P|x.2.1<10} (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

theorem raw_actual_corrected_not_raw_domain :
    let C := actualNativeSignedAffineChart (ContinuousLinearEquiv.refl ℝ ℝ) squareTail squareTail_smooth originalHalfChart
    let p : P := (5,17,3)
    p∉originalHalfChart.source ∧ p∈C.source ∧ C p=(5,8,3) ∧ C.target=originalHalfChart.target := by
  refine ⟨?_,?_,?_,actualNativeSignedAffineChart_target _ _ _ _⟩
  · change ¬ ((17:ℝ)<10)
    norm_num
  · apply (actualNativeSignedAffineChart_source _ _ _ _ ((5,17,3):P)).2
    change (17:ℝ)-3*3<10
    norm_num
  · rw [actualNativeSignedAffineChart_apply]
    change (5,(17:ℝ)-3*3,3)=(5,8,3)
    norm_num

#print axioms actualNativeSignedAffineShear_apply
#print axioms actualNativeSignedAffineShear_symm_apply
#print axioms actualNativeSignedAffineChart_source
#print axioms actualNativeSignedAffineChart_target
#print axioms actualNativeSignedAffineChart_apply
#print axioms actualNativeSignedAffineChart_axis
#print axioms actualOriginalMoment_invariant_of_abelian
#print axioms actualNativeMomentFreeTail_smooth
#print axioms exists_actualNativeOriginalSignedChart_of_affine
#print axioms exists_actualBookNativeComparison_from_originalAffineCharts
#print axioms raw_actual_square_nonlinear_inverse
#print axioms raw_actual_corrected_not_raw_domain
end RawActualNativeOriginalAffineSignedChart
