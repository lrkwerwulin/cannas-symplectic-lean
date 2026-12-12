import CannasHarness.Chapter30ActualOriginalTorusDHAbsoluteContinuity
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology MeasureTheory Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawEffectiveTorusAC
open Ch27MorseFixed Ch27NativeMomentRegularity
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "E" => RealCoordinates (2*2)
local notation "J" => Fin 2
local notation "D" => CircleProductModel J
local notation "L" => (D →L[ℝ] ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Genuine rank two, explicit original period-one coordinate
derivatives, the actual original pushforward measure and no
regular-value, critical-measure or freeness premise. -/
theorem raw_effective_two_torus_DH_full_AC :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction D (J→Circle) E M)
      (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=2) w)
      (μ : M→L), IsMomentMap ψ w μ →
      (∀ g : J→Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      Measure.map (fun p i => μ p (actualNativePeriodizationJet (Pi.single i 1))) η.measure ≪
        (volume : Measure (J→ℝ)) := by
  letI := standardCircleProductChartedSpace J
  intro ψ w η μ hμ hEff
  have h := actual_effective_book_torus_DH_absolutelyContinuous ψ w η μ hμ hEff
  exact h

#print axioms raw_effective_two_torus_DH_full_AC
end CannasHarness.Smooth.Ch30BookCircle.RawEffectiveTorusAC
