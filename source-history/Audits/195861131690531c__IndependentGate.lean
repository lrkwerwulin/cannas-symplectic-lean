import CannasHarness.Chapter30ActualPhaseFirstCompleteCoverMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoareaRaw
open Ch30ActualPhaseCoarea Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (G×X)] [BorelSpace (G×X)]

omit [MeasurableSpace (G×X)] [BorelSpace (G×X)] in
/-- Actual nonrectangular Borel test; no supplied density
measurability, stable sheet count, or reduced-volume formula. -/
theorem actual_original_local_phase_section_integrals
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (Q : ActualCoareaPhaseWindowData W μ I J)
    (U : Set (D×(TD×KS))) (hU : MeasurableSet U) (hUO : U⊆Q.domain) :
    let ρ (c : TD) := ∫⁻ z : KS,
      (∫⁻ θ in {v : D | (v,c,z)∈U}, actualCoareaPhaseCoordinateDensity Q.phase hmul θ ∂b.addHaar) *
      actualCoareaReducedCoordinateDensity W Q.split μ hμ hmul Q.first d (c,z) ∂d.addHaar
    Measurable ρ ∧
      Measure.map μ (η.measure.restrict (actualCoareaProductParam W Q.phase Q.split '' U)) =
        ((actualCoareaContinuousDualBasis b).addHaar).withDensity ρ := by
  exact ⟨actual_original_coarea_phase_first_density_measurable W Q.phase Q.split μ hμ hmul Q.first b d
    hω Q.order Q.stockCenter Q.domain Q.domain.isOpen Q.domain_nested Q.stock_nested U hU hUO,
    actual_original_moment_pushforward_eq_phase_first_on_piece W Q.phase Q.split μ hμ hmul Q.first b d
      η hω Q.order Q.stockCenter Q.domain Q.domain.isOpen Q.domain_nested Q.original_inj Q.stock_nested U hU hUO⟩

variable {H : Type*} [Group H] [Fintype H] [MulAction H (G×X)]
  (hCov : IsQuotientCoveringMap W.projection H)
  [SecondCountableTopology M] [LindelofSpace (G×X)]
  [IsManifold 𝓘(ℝ,D) ∞ G] [Nonempty (G×X)]

include hCov in
/-- Countable full preimage coverage is obtained, not supplied.
The factor is outside the sum over that exact complete set. -/
theorem actual_original_complete_phase_cover_borel_test
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) :
    ∃ Q : ℕ→ActualCoareaPhaseWindowData W μ I J,
      ∀ A : Set M, MeasurableSet A → A⊆W.image →
        (⋃ i,actualCoareaSourceParam (Q i).phase (Q i).split '' actualCoareaOwnedParameters Q A i) =
          W.ambient ⁻¹' A ∧
        ∀ V : Set TD, MeasurableSet V →
          Measure.map μ (η.measure.restrict A) V =
            ∫⁻ c in V, (Fintype.card H:ℝ≥0∞)⁻¹ *
              ∑' i, (∫⁻ z : KS,
                (∫⁻ θ in {v : D | (v,c,z)∈actualCoareaOwnedParameters Q A i},
                  actualCoareaPhaseCoordinateDensity (Q i).phase hmul θ ∂b.addHaar) *
                actualCoareaReducedCoordinateDensity W (Q i).split μ hμ hmul (Q i).first d (c,z)
                  ∂d.addHaar)
              ∂(actualCoareaContinuousDualBasis b).addHaar := by
  obtain ⟨Q,hQ,hLaw⟩ := exists_actual_original_complete_finite_footprint_phase_first_law W μ hμ hmul
    b d hCov η hω
  refine ⟨Q,fun A hA hAO=>⟨?_,?_⟩⟩
  · simp_rw [actual_coarea_owned_parameters_image]
    exact actual_coarea_owned_upstairs_union Q hQ A
  · intro V hV
    exact (congrArg (fun m : Measure TD=>m V) (hLaw A hA hAO).2).trans (withDensity_apply _ hV)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]
  [IsManifold 𝓘(ℝ,ES) ∞ M] [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (G×X)] [BorelSpace (G×X)] [Fintype H] [SecondCountableTopology M]
  [LindelofSpace (G×X)] [IsManifold 𝓘(ℝ,D) ∞ G] [Nonempty (G×X)] in
include hCov in
theorem actual_original_deck_invariance_produces_saturated_domain
    (S : Set (G×X)) (hS : ∀ h : H,∀ x∈S,h•x∈S) :
    ∀ x : G×X,W.ambient x∈W.ambient '' S ↔ x∈S := by
  intro x
  exact Set.ext_iff.mp (actual_phase_cover_invariant_eq_complete_preimage W hCov S hS) x

#print axioms actual_original_local_phase_section_integrals
#print axioms actual_original_complete_phase_cover_borel_test
#print axioms actual_original_deck_invariance_produces_saturated_domain
end CannasHarness.Smooth.Ch30ActualPhaseCoareaRaw
