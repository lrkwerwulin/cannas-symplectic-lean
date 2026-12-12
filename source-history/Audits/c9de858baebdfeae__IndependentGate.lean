import CannasHarness.Chapter30ActualOriginalCircleDHAbsoluteContinuity
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology MeasureTheory Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawCriticalAC
open Ch27MorseFixed

local notation "E" => RealCoordinates (2*1)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Audit from actual native stock-circle, original moment identity
and one moved point. No critical-null or regular-value premise. -/
theorem raw_effective_period_one_full_scalar_DH
    (ψ : SmoothAction StockCircleModel Circle E M)
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=1) w)
    (μ : M→StockCircleModel→L[ℝ]ℝ) (hμ : IsMomentMap ψ w μ)
    (hEff : ∀ g : Circle, (∀ p : M, ψ.action g p=p) → g=1) :
    Measure.map (fun p => μ p (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,StockCircleModel)
      (fun t : ℝ => Circle.exp (2*Real.pi*t)) 0 (1:ℝ))) η.measure ≪ (volume : Measure ℝ) :=
  actual_effective_book_circle_DH_absolutelyContinuous ψ w η μ hμ hEff

/-- The actual inverse image of a point has zero mass even when that
point is the value of a nonempty fixed component. -/
theorem raw_effective_period_one_every_fiber_null
    (ψ : SmoothAction StockCircleModel Circle E M)
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=1) w)
    (μ : M→StockCircleModel→L[ℝ]ℝ) (hμ : IsMomentMap ψ w μ)
    (hEff : ∀ g : Circle, (∀ p : M, ψ.action g p=p) → g=1) (a : ℝ) :
    η.measure ((fun p => μ p actualBookCircleGenerator) ⁻¹' {a})=0 := by
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun p => μ p actualBookCircleGenerator) :=
    (ContinuousLinearMap.apply ℝ ℝ actualBookCircleGenerator).contDiff.contMDiff.comp hμ.smooth
  rw [← Measure.map_apply hf.continuous.measurable (measurableSet_singleton a)]
  exact actual_effective_book_circle_DH_absolutelyContinuous ψ w η μ hμ hEff
    (measure_singleton a)

#print axioms raw_effective_period_one_full_scalar_DH
#print axioms raw_effective_period_one_every_fiber_null
end CannasHarness.Smooth.Ch30BookCircle.RawCriticalAC
