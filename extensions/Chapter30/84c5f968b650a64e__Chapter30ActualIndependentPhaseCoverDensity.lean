import CannasHarness.Chapter30ActualIndependentRegularLiouvilleDensity
import CannasHarness.Chapter30ActualPhaseProjectionEverywhereRegular
import CannasHarness.Chapter30ActualOriginalOpenCoverMeasure

/-! Independently calculate a genuine density on the entire adapted
phase cover of the actual regular orbit window. This proof does not
use any finite-cover degree, density downstairs, or properness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30IndependentUpstairsDensity
open Ch30ActualCoverLiouville Ch30FiniteCoverVolume

variable {n : ℕ} {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace G] [ChartedSpace D G] [TopologicalSpace X] [ChartedSpace B X]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [MeasurableSpace (G×X)] [BorelSpace (G×X)] [SecondCountableTopology (G×X)]

local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IProd" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem actual_adapted_phase_cover_independent_density
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O)
    (hq : IsLocalDiffeomorph IProd IE ∞ q)
    (hPhase : (Subtype.val : O→M) ∘ q = fun t : G×X=>ψ.action t.1 (s t.2))
    [MeasurableSpace TD] [BorelSpace TD] (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IProd q hq
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IProd q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IProd q hq (actual_dh_original_open_symplectic (n:=n) w O)
    ∀ ηUp : LiouvilleMeasure wUp,
      ∃ ρ : TD→ℝ≥0∞,Measurable ρ ∧
        Measure.map (μ ∘ (Subtype.val : O→M) ∘ q) ηUp.measure=ν.withDensity ρ := by
  let j : O→M := Subtype.val
  let F : G×X→M := j ∘ q
  have hj : IsLocalDiffeomorph IE IE ∞ j := actual_dh_open_inclusion_local_diff O
  have hF : IsLocalDiffeomorph IProd IE ∞ F := fun p=>(hq p).comp IE M (hj (q p))
  have hF' : IsLocalDiffeomorph IProd IE ∞ (fun t : G×X=>ψ.action t.1 (s t.2)) := by
    change F=_ at hPhase
    rwa [←hPhase]
  have hReg (p : G×X) : Surjective (mfderiv IE Iμ μ (F p) : ES→L[ℝ]TD) := by
    change F=_ at hPhase
    rw [hPhase]
    exact actual_original_moment_regular_on_native_phase_product ψ w μ hμ s hF' hmul p.1 p.2
  letI := actualCoverAdaptedChartedSpace (E:=ES) IProd q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IProd q hq
  intro wUp ηUp
  have hQ₁ : IsLocalDiffeomorph IE IE ∞ q := actual_cover_adapted_local_diffeomorph IProd q hq
  have hF₁ : IsLocalDiffeomorph IE IE ∞ F := fun p=>(hQ₁ p).comp IE M (hj (q p))
  have hAll (p : G×X) : Surjective (mfderiv IE Iμ (μ∘F) p : ES→L[ℝ]TD) :=
    (actual_native_finite_cover_moment_regular_iff F hF₁ μ hμ.smooth p).2 (hReg p)
  haveI : FiniteDimensional ℝ TD := inferInstance
  exact actual_native_submersion_Liouville_pushforward_density (n:=n) wUp ηUp (μ∘F)
    (hμ.smooth.comp hF₁.contMDiff) hAll ν

#print axioms actual_adapted_phase_cover_independent_density
end CannasHarness.Smooth.Ch30IndependentUpstairsDensity
