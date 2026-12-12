import CannasHarness.Chapter30ActualProperMapRealDensity
import CannasHarness.Chapter30ActualOriginalTorusDHAbsoluteContinuity
import CannasHarness.Chapter30ActualNativeLiouvilleMeasure

/-! Existence of the finite real-valued nonnegative Radon–Nikodym
representative of the original proper effective torus DH measure.
The original bundled Liouville carrier is constructed from the actual
symplectic form. Only the polynomial clause of §30.3 is not claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Topology MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ} {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "E" => RealCoordinates (2*n)
local notation "TD" => (CircleProductModel I→L[ℝ]ℝ)

/-- The originally normalized proper Hamiltonian torus moment has a
genuine nonnegative real Borel density. The μ in the properness
hypothesis is the actual original native dual-valued moment. -/
theorem actual_proper_effective_book_torus_DH_has_real_density :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I→Circle) E M)
      (w : SymplecticForm E M) (μ : M→TD), IsMomentMap ψ w μ → IsProperMap μ →
      (∀ g : I→Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      let η := actualBookNativeLiouvilleMeasure (m:=n) w
      let ν : Measure (I→ℝ) := volume
      let μH := duistermaatHeckmanMeasure η (fun p => actualBookTorusDualCoordinates (μ p))
      ∃ d : (I→ℝ)→ℝ, Measurable d ∧ (∀ x,0≤d x) ∧
        μH=ν.withDensity (fun x => ENNReal.ofReal (d x)) ∧
        (∀ K : Set (I→ℝ), MeasurableSet K → μH K=∫⁻ x in K,ENNReal.ofReal (d x) ∂ν) ∧
        (∀ K : Set (I→ℝ), IsCompact K →
          IntegrableOn d K ν ∧ (μH K).toReal=∫ x in K,d x ∂ν) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hProper hEff
  let η := actualBookNativeLiouvilleMeasure (m:=n) w
  let ν : Measure (I→ℝ) := volume
  let f : M→I→ℝ := actualBookTorusDualCoordinates ∘ μ
  let μH := duistermaatHeckmanMeasure η f
  have hF : IsProperMap f :=
    actualBookTorusDualCoordinates.toHomeomorph.isProperMap.comp hProper
  have hAC : μH ≪ ν := actual_effective_book_torus_DH_absolutelyContinuous ψ w η μ hμ hEff
  haveI : IsFiniteMeasureOnCompacts μH := actual_proper_liouville_map_finite_on_compacts w η f hF
  obtain ⟨d,hd,hn,hEq,hB,hInt⟩ := actual_proper_liouville_pushforward_has_real_density w η f hF ν hAC
  refine ⟨d,hd,hn,hEq,hB,fun K hK => ?_⟩
  exact hInt K hK.isClosed.measurableSet hK.measure_lt_top

#print axioms actual_proper_effective_book_torus_DH_has_real_density
end CannasHarness.Smooth.Ch30BookCircle
