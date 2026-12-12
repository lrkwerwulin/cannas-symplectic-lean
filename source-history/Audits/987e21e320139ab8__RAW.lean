import CannasHarness.Chapter14ActualHW10CanonicalComplexBrackets
import CannasHarness.Chapter14ActualHW10SmoothCommutation
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true

open scoped ContDiff Manifold
open VectorField
open CannasHarness.Smooth.HW10Actual

universe u w

theorem rawHomework10_1a_only_smooth_fields
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (J : NativeEnd E M) (hSq : ∀ p v, J p (J p v)= -v)
    (hJs : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞ (nativeEndTangentMap J))
    (h : ∀ V W, NativeSmoothField V → NativeSmoothField W → ∀ p,
      mlieBracket 𝓘(ℝ,E) (nativeAct J V) W p=J p (mlieBracket 𝓘(ℝ,E) V W p))
    (V W : NativeField E M) (hV : NativeSmoothField V) (hW : NativeSmoothField W) (p : M) :
    mlieBracket 𝓘(ℝ,E) (nativeAct J V) (nativeAct J W) p -
      J p (mlieBracket 𝓘(ℝ,E) V (nativeAct J W) p) -
      J p (mlieBracket 𝓘(ℝ,E) (nativeAct J V) W p) -
      mlieBracket 𝓘(ℝ,E) V W p=0 :=
  nativeGeneralNijenhuis_zero_of_smooth_tangent_end J hSq hJs h V W hV hW p

abbrev HW10ComplexSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

theorem rawHomework10_2c_canonical_J_smooth_in_actual_charts (n : ℕ)
    (M : Type w) [TopologicalSpace M] [ChartedSpace (HW10ComplexSpace n) M]
    [IsManifold 𝓘(ℂ,HW10ComplexSpace n) ∞ M] (p : M) :
    ContDiffOn ℝ ∞ (canonicalTangentEndInChart p) (extChartAt 𝓘(ℝ,HW10ComplexSpace n) p).target :=
  canonicalTangentEndInChart_contDiffOn p

theorem rawHomework10_2c_native_Nijenhuis_zero_on_complex_manifold (n : ℕ)
    (M : Type w) [TopologicalSpace M] [ChartedSpace (HW10ComplexSpace n) M]
    [IsManifold 𝓘(ℂ,HW10ComplexSpace n) ∞ M] (V W : M→HW10ComplexSpace n) (p : M) :
    nativeRealBracket (fun q => Complex.I • V q) (fun q => Complex.I • W q) p -
      Complex.I • nativeRealBracket V (fun q => Complex.I • W q) p -
      Complex.I • nativeRealBracket (fun q => Complex.I • V q) W p -
      nativeRealBracket V W p=0 :=
  canonicalComplexNijenhuis_zero V W p

#print axioms rawHomework10_1a_only_smooth_fields
#print axioms rawHomework10_2c_canonical_J_smooth_in_actual_charts
#print axioms rawHomework10_2c_native_Nijenhuis_zero_on_complex_manifold
