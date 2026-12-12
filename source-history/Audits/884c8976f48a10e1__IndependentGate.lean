import CannasHarness.Chapter30ActualRegularBookCoverIndependentDH

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30DirectRegularSource
open CannasHarness.Smooth.Ch30IndependentUpstairsDensity
open CannasHarness.Smooth.Ch30ActualCoverLiouville
open CannasHarness.Smooth.Ch30ActualNativeOrbitWindow
open CannasHarness.Smooth.Ch30FiniteStabilizerChart
open CannasHarness.Smooth.Ch30FiniteCoverVolume
namespace CannasActualIndependentUpstairsDensityAudit

section Generic
variable {n : ℕ} {P F : Type*} [TopologicalSpace P] [ChartedSpace (RealCoordinates (2*n)) P]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ P] [MeasurableSpace P] [BorelSpace P]
  [SecondCountableTopology P] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem raw_native_regular_density_on_every_actual_Borel_set
    (w : SymplecticForm (RealCoordinates (2*n)) P) (η : LiouvilleMeasure w)
    (f : P→F) (hf : ContMDiff 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,F) ∞ f)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    ∃ ρ : F→ℝ≥0∞, Measurable ρ ∧
      ∀ T : Set F, MeasurableSet T →
        η.measure (f ⁻¹' T ∩ {p | Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,F) f p)}) =
          ∫⁻ z in T, ρ z ∂ν := by
  obtain ⟨ρ,hρ,hD⟩ := actual_native_regular_Liouville_pushforward_density (n:=n) w η f hf ν
  refine ⟨ρ,hρ,fun T hT=>?_⟩
  have h := congrArg (fun m : Measure F=>m T) hD
  rwa [Measure.map_apply hf.continuous.measurable hT,
    Measure.restrict_apply (hf.continuous.measurable hT),withDensity_apply ρ hT] at h
end Generic

section Original
variable {n : ℕ} {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

/-- The native actual original measure is tested directly on Borel
preimages. No local cover, upstairs measure or density are provided. -/
theorem raw_original_orbit_window_has_reciprocal_density
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : ES→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    [MeasurableSpace TD] [BorelSpace TD] (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    ∃ O : Opens M, ψ.orbit p⊆(O:Set M) ∧ ∃ ρ : TD→ℝ≥0∞, Measurable ρ ∧
      ∀ T : Set TD, MeasurableSet T →
        η.measure (μ ⁻¹' T ∩ O) =
          ∫⁻ z in T, (Fintype.card (ψ.stabilizer p):ℝ≥0∞)⁻¹ * ρ z ∂ν := by
  letI := actualBookRegularAction ψ
  obtain ⟨A,V,W,hO,hOrb,_,_,_,ρ,_,hρ,_,hDown⟩ :=
    exists_actual_book_regular_orbit_window_independent_DH_density (n:=n) ψ w η μ hμ p hR hmul ν
  let O : Opens M := ⟨actualSliceOrbitImage (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V),hO⟩
  refine ⟨O,hOrb,ρ,hρ,fun T hT=>?_⟩
  have h := congrArg (fun m : Measure TD=>m T) hDown
  rw [Measure.map_apply hμ.smooth.continuous.measurable hT,
    Measure.restrict_apply (hμ.smooth.continuous.measurable hT),withDensity_apply _ hT] at h
  exact h
end Original

#print axioms raw_native_regular_density_on_every_actual_Borel_set
#print axioms raw_original_orbit_window_has_reciprocal_density
end CannasActualIndependentUpstairsDensityAudit
