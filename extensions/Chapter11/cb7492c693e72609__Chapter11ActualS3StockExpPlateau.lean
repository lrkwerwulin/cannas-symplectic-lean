import CannasHarness.Chapter11ActualS3PatchedPrimitiveChartPair
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The actual C∞ plateau for the true two-pole S³ chart patch.
This removes only the auxiliary cutoff input, not any local primitive
or scalar overlap-potential requirement in the original problem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Set
open scoped ContDiff
open Ch11ActualS3Stereo

def actualStockPlateau12 : ActualPlateau12 where
  f r := Real.smoothTransition (r - 1)
  smooth := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  zero_le_one r hr := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr)
  one_ge_two r hr := Real.smoothTransition.one_of_one_le (by linarith)

theorem actual_stock_plateau_values (r : ℝ) :
    actualStockPlateau12.f r = Real.smoothTransition (r-1) ∧
      0 ≤ actualStockPlateau12.f r ∧ actualStockPlateau12.f r ≤ 1 :=
  ⟨rfl, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

def actual_s3_two_pole_gluing_with_stock_cutoff
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {h : X → ℝ} {A B : X → Cov} {Ω₁ Ω₂ : X → AltTwo}
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X))
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAN : ∀ x, actualCoordinateExterior A x = Ω₁ x)
    (hBS : ∀ y, actualCoordinateExterior B y = Ω₂ y)
    (hpot : ∀ x : X, x ≠ 0 → HasFDerivAt h (actualStereoPrimitiveDifference s hs ht A B x) x) :
    ActualSmoothPrimitiveChartPair s hs ht Ω₁ Ω₂ :=
  actual_given_overlap_potential_patches_primitive_charts s hs ht actualStockPlateau12
    hh hA hB hAN hBS hpot

#print axioms actualStockPlateau12
#print axioms actual_stock_plateau_values
#print axioms actual_s3_two_pole_gluing_with_stock_cutoff
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

