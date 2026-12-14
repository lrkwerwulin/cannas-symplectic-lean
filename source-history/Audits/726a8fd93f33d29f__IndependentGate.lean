import CannasHarness.Chapter30ActualCompactOpenChartStokes

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff
namespace CannasHarness.Smooth.Ch30ActualVolumeStokesIndependent
open Ch30ActualVolumeStokes

theorem literal_compact_real_directional_lebesgue
    (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (v : ℝ) :
    (∫ x, (fderiv ℝ f x) v ∂(volume : Measure ℝ))=0 :=
  actual_compact_support_directional_integral_zero volume f hf hs v

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

theorem literal_compact_open_euclidean_two_form_integral_zero
    (U K : Set E₂) (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (θ : E₂→E₂ [⋀^Fin 1]→L[ℝ]ℝ) (hθ : ContDiffOn ℝ ∞ θ U)
    (hz : ∀ x∈U, x∉K → θ x=0) (u : Fin 2→E₂) :
    (∫ x in U, extDerivWithin θ U x u ∂(volume : Measure E₂))=0 :=
  actual_compact_open_euclidean_stokes volume U K hU hK hKU θ hθ hz u

#print axioms literal_compact_real_directional_lebesgue
#print axioms literal_compact_open_euclidean_two_form_integral_zero
end CannasHarness.Smooth.Ch30ActualVolumeStokesIndependent
