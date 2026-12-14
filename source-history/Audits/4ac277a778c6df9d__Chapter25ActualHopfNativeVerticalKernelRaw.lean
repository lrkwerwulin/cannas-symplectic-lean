import CannasHarness.Chapter25ActualHopfNativeVerticalKernel

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (Radian)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace

theorem rawOriginalHopfKernelExactlyDiagonalRadianLine (z : HopfS3) :
    (mfderiv 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,ℂ) actualHopfRound z).ker =
      Submodule.span ℝ
        {mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 3 → ℝ)
          (fun t : ℝ => rotate (Multiplicative.ofAdd (t : Radian)) z) 0
          (1 : ℝ)} :=
  actualHopfRound_mfderiv_kernel z

theorem rawOriginalHopfDiagonalRadianGeneratorNonzero (z : HopfS3) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 3 → ℝ)
      (fun t : ℝ => rotate (Multiplicative.ofAdd (t : Radian)) z) 0
      (1 : ℝ) ≠ 0 :=
  actualHopfVerticalGenerator_nonzero z

#print axioms rawOriginalHopfKernelExactlyDiagonalRadianLine
#print axioms rawOriginalHopfDiagonalRadianGeneratorNonzero
