import CannasHarness.Chapter30ActualOriginalTorusDHRealDensity
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle.RawTrueDHDensity
open Ch27NativeMomentRegularity
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "E" => RealCoordinates (2*2)
local notation "J" => Fin 2
local notation "D" => CircleProductModel J
local notation "L" => (D →L[ℝ] ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Literal rank-two proper original moment, canonical Liouville
and real nonnegative representative, including ALL Borel sets. -/
theorem raw_actual_rank_two_book_DH_real_density_all_borel :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction D (J→Circle) E M)
      (w : SymplecticForm E M) (μ : M→L), IsMomentMap ψ w μ → IsProperMap μ →
      (∀ g : J→Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      let dμ := Measure.map (fun (p : M) (i : J) => μ p
        (actualNativePeriodizationJet (Pi.single i 1))) (actualBookNativeLiouvilleMeasure (m:=2) w).measure
      ∃ d : (J→ℝ)→ℝ, Measurable d ∧ (∀ x,0≤d x) ∧
        (∀ K : Set (J→ℝ), MeasurableSet K → dμ K=∫⁻ x in K,ENNReal.ofReal (d x) ∂volume) ∧
        (∀ K : Set (J→ℝ), IsCompact K →
          IntegrableOn d K volume ∧ (dμ K).toReal=∫ x in K,d x ∂volume) := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hProper hEff
  obtain ⟨d,hd,hn,_hEq,hB,hInt⟩ :=
    actual_proper_effective_book_torus_DH_has_real_density ψ w μ hμ hProper hEff
  exact ⟨d,hd,hn,hB,hInt⟩

#print axioms raw_actual_rank_two_book_DH_real_density_all_borel
end CannasHarness.Smooth.Ch30BookCircle.RawTrueDHDensity
