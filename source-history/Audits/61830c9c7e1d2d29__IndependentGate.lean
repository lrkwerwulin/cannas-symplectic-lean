import CannasHarness.Chapter30ActualOriginalRegularBetaWithoutFiniteInput

/-! Start from the actual original moment map and its rank
condition. No closed-subgroup classification, finite-stabilizer
input, inferred free action, or supplied quotient measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualRegularStabilizerFinite.Independent
open Ch30ActualBetaBorelGluing Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualLiteralImageLevelOrbitQuotient

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

omit [T2Space G] in
theorem raw_regular_original_hamiltonian_stabilizer_no_lie_direction_and_finite
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (p : M)
    (hR : Surjective (mfderiv IS Iμ μ p : ES→L[ℝ]TD)) :
    (∀ X : D,ψ.fundamental X p=0 ↔ X=0) ∧
    (∀ (u : ℝ→G) (t : ℝ),u t=1 → MDifferentiableAt 𝓘(ℝ,ℝ) ID u t →
      (∀ᶠ s in 𝓝 t,u s∈ψ.stabilizer p) → mfderiv 𝓘(ℝ,ℝ) ID u t=0) ∧
    Finite (ψ.stabilizer p) :=
  ⟨actual_original_regular_fundamental_eq_zero_iff μ hμ p hR,
    actual_original_regular_stabilizer_path_jet_zero μ hμ p hR,
    actual_original_regular_stabilizer_is_finite μ hμ p hR⟩

variable [SecondCountableTopology M]

theorem raw_regular_orbit_countable_actual_cover_without_finite_input
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    let R := actualOriginalRegularOrbitOpen hω μ hμ hmul c
    let P := ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c
    letI := borel Q
    ∃ I : Set P,I.Countable ∧
      (⋃ W∈I,(W.openImage:Set Q))=
        {q | ∃ (x : M) (hx : μ x=c),
          actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨x,hx⟩=q ∧
            Surjective (mfderiv IS Iμ μ x : ES→L[ℝ]TD)} ∧
      ∃! ν : Measure R,∀ W : P,(Measure.map (Subtype.val : R→Q) ν).restrict W.openImage=
        W.betaMeasure hω := by
  obtain ⟨I,hI,hU,h⟩ := actual_original_regular_orbit_beta_countable_cover_and_measure hω μ hμ hmul c
  refine ⟨I,hI,hU.trans ?_,h⟩
  ext q
  constructor
  · rintro ⟨z,he,hR⟩
    exact ⟨z.val,z.property,he,hR⟩
  · rintro ⟨x,hx,he,hR⟩
    exact ⟨⟨x,hx⟩,he,hR⟩

theorem raw_regular_value_entire_original_quotient_beta_measure
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD)
    (hRegularValue : ∀ x : M,μ x=c → Surjective (mfderiv IS Iμ μ x : ES→L[ℝ]TD)) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI := borel Q
    ∃! ν : Measure Q,∀ P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c,
      ν.restrict P.openImage=P.betaMeasure hω :=
  actual_original_beta_measure_at_regular_value hω μ hμ hmul c (fun z=>hRegularValue z.val z.property)

#print axioms raw_regular_original_hamiltonian_stabilizer_no_lie_direction_and_finite
#print axioms raw_regular_orbit_countable_actual_cover_without_finite_input
#print axioms raw_regular_value_entire_original_quotient_beta_measure
end CannasHarness.Smooth.Ch30ActualRegularStabilizerFinite.Independent
