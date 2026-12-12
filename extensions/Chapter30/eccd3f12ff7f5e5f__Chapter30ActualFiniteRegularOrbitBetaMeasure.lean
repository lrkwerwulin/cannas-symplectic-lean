import CannasHarness.Chapter30ActualFiniteRegularOrbitOpen

/-! Select countably many of the truly constructed original
windows, with exact coverage of the actual finite-regular orbit
open. Paste the original normalized beta measures there;
no whole-level extension is claimed unless every level point
really satisfies the stated rank and finite-stabilizer conditions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteRegularBetaMeasure
open Ch30ActualBetaBorelGluing Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualLiteralImageLevelOrbitQuotient

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem actual_original_finite_regular_orbit_beta_countable_cover_and_measure
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    let R := actualOriginalFiniteRegularOrbitOpen hω μ hμ hmul c
    let P := ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c
    letI := borel Q
    ∃ I : Set P,I.Countable ∧ (⋃ W∈I,(W.openImage:Set Q))=(R:Set Q) ∧
      ∃! ν : Measure R,∀ W : P,(Measure.map (Subtype.val : R→Q) ν).restrict W.openImage=
        W.betaMeasure hω := by
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  let R := actualOriginalFiniteRegularOrbitOpen hω μ hμ hmul c
  let P := ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c
  letI : MeasurableSpace Q := borel Q
  let F : P→P := id
  have hCover : (actualOriginalCoarseBetaFamilyOpen F:Set Q)=(R:Set Q) :=
    actual_original_finite_regular_orbit_set_eq_window_union hω μ hμ hmul c
  obtain ⟨I,hI,hU⟩ := actual_original_coarse_beta_family_countable_subcover F
  exact ⟨I,hI,hU.trans hCover,existsUnique_actual_original_beta_measure_on_covered_open hω F R hCover⟩

/-- Whole literal quotient only under the explicit hypothesis
that all original points of this level really are regular and
have finite stabilizer. This is still a Borel measure theorem,
not a reduced-volume identification. -/
theorem actual_original_beta_measure_on_everywhere_finite_regular_level
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD)
    (hAll : ∀ z : ActualNativeFixedLevel μ c,
      Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD) ∧ Finite (ψ.stabilizer z.val)) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI := borel Q
    ∃! ν : Measure Q,∀ P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c,
      ν.restrict P.openImage=P.betaMeasure hω := by
  let L := ActualNativeFixedLevel μ c
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  let P := ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : SecondCountableTopology Q := actual_original_literal_orbit_second_countable μ hμ c
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  let p : L→Q := actualOriginalLiteralFixedLevelOrbitClass μ hμ c
  have hp : Surjective p := isQuotientMap_quotient_mk'.surjective
  have hFull : actualOriginalFiniteRegularOrbitSet μ hμ c=univ := by
    refine Set.eq_univ_of_forall fun q=>?_
    obtain ⟨z,rfl⟩ := hp q
    exact ⟨z,rfl,hAll z⟩
  have hCover : (⋃ W : P,(W.openImage:Set Q))=((⊤ : Opens Q):Set Q) :=
    (actual_original_finite_regular_orbit_set_eq_window_union hω μ hμ hmul c).trans hFull
  obtain ⟨ν,⟨_,hν⟩,hUnique⟩ := actual_Borel_measure_pasting_on_open
    (fun W : P=>W.openImage) (fun W=>W.betaMeasure hω) ⊤ hCover
    (fun W W'=>W.betaMeasure_compatible hω W')
  refine ⟨ν,fun W=>(hν W).trans (W.betaMeasure_supported hω),fun ν' e=>?_⟩
  exact hUnique ν' ⟨by simp,fun W=>(e W).trans (W.betaMeasure_supported hω).symm⟩

#print axioms actual_original_finite_regular_orbit_beta_countable_cover_and_measure
#print axioms actual_original_beta_measure_on_everywhere_finite_regular_level
end CannasHarness.Smooth.Ch30ActualFiniteRegularBetaMeasure
