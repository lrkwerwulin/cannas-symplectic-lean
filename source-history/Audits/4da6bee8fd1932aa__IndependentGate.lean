import CannasHarness.Chapter30ActualBookDHMeasure

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 45000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal BigOperators CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle.RawWholeBand
open Ch30ActualCircleCoupling

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {O : Opens M}
local notation "J" => nativeMomentInterval c


/-- Invoke the full compact free-band law using actual bundle,
manifold forms and model, and reduce the stock period-one
moment without asking for a density or a chart partition. -/
theorem raw_period_one_compact_free_moment
    (hc : 0<c)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G)
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hμModel : ∀ q : Z×J, μ (ψ q:M)=(q.2:ℝ))
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n+1) w)
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβs : β.IsSmooth)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hModel : (Form.pullback (fun p : Z×J => (ψ p:M)) w.form : Form (F×ℝ) (Z×J) 2)=
      actualNativeCouplingForm (Form.pullback π omega) α)
    (wred : J→SymplecticForm E B) (hred : ∀ t, (wred t).form=omega-(t:ℝ) • β)
    (ηred : ∀ t : J, LiouvilleMeasure (n:=n) (wred t))
    (hBand : (O:Set M)=μ ⁻¹' Ioo (-c) c)
    (hUnit : j.scale=1) :
    let ρ : ℝ→ℝ≥0∞ := actualBookFootprintReducedMass (n:=n) wred ηred univ
    Measurable ρ ∧ (duistermaatHeckmanMeasure η μ).restrict (Ioo (-c) c) =
      ((volume : Measure ℝ).restrict (Ioo (-c) c)).withDensity ρ := by
  have h := actual_book_period_one_DH_measure_on_compact_free_band hc φ π hπ j ψ μ hμ hμModel
    w η omega β hω hβs α hα hβ hNorm hModel wred hred ηred hBand
  simpa only [hUnit,one_mul,abs_one,div_one] using h

theorem raw_clock_negative_full_restriction (g : ℝ→ℝ≥0∞) (hg : Measurable g) :
    Measure.map (fun t : ℝ => (-2)*t)
      (((volume : Measure ℝ).restrict (Ioo (-1) 1)).withDensity
        (fun t => ENNReal.ofReal 2 * g t)) =
      ((volume : Measure ℝ).restrict (Ioo (-2) 2)).withDensity (fun t => g (t/(-2))) := by
  convert actual_circle_clock_density_rescale_on_band (-2) 1 (by norm_num : (-2:ℝ)≠0) g hg using 1 <;>
    norm_num

#print axioms raw_period_one_compact_free_moment
#print axioms raw_clock_negative_full_restriction
end CannasHarness.Smooth.Ch30BookCircle.RawWholeBand
