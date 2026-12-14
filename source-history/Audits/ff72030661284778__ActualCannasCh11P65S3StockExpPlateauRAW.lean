import CannasHarness.Chapter11ActualS3StockExpPlateau

/-! Check the actual exp(-1/x) cutoff and the absence of an additional
cutoff assumption in the genuine two-chart gluing statement. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
noncomputable section
open Set
open scoped ContDiff
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

theorem raw_stock_plateau_is_exp_ratio_with_exact_plateaux (r : ℝ) :
    actualStockPlateau12.f r =
      expNegInvGlue (r-1) / (expNegInvGlue (r-1) + expNegInvGlue (1-(r-1))) ∧
      (r ≤ 1 → actualStockPlateau12.f r = 0) ∧
      (2 ≤ r → actualStockPlateau12.f r = 1) :=
  ⟨rfl, actualStockPlateau12.zero_le_one r, actualStockPlateau12.one_ge_two r⟩

theorem raw_glued_chart_pair_needs_no_supplied_cutoff
    (A B : X → Cov) (ΩN ΩS : X → AltTwo) (h : X → ℝ)
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X)) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hN : ∀ x, actualCoordinateExterior A x = ΩN x)
    (hS : ∀ y, actualCoordinateExterior B y = ΩS y)
    (hpot : ∀ x : X, x ≠ 0 → HasFDerivAt h
      (actualStereoPrimitiveDifference 1 actualNorthSign actualSouthSign A B x) x) :
    Nonempty (ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign ΩN ΩS) :=
  ⟨actual_s3_two_pole_gluing_with_stock_cutoff 1 actualNorthSign actualSouthSign hh hA hB hN hS hpot⟩

#print axioms raw_stock_plateau_is_exp_ratio_with_exact_plateaux
#print axioms raw_glued_chart_pair_needs_no_supplied_cutoff

