import CannasHarness.Chapter30ActualFiniteRegularOrbitBetaMeasure

/-! Raw checks start from a true original ambient regular point
and actual finite stabilizer, not from a supplied slice packet.
Audit exact raw-point coverage, and distinguish the finite-
regular open from the conditional whole-level case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteRegularBetaMeasure.Independent
open Ch30ActualBetaBorelGluing Ch30ActualCoarseBetaAgreement Ch30ActualCrossWindow
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualSliceLevelAtlas

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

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

theorem raw_actual_finite_regular_point_has_native_beta_packet
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (c : TD) (x : M) (hx : μ x=c)
    (hR : Surjective (mfderiv IS Iμ μ x : ES→L[ℝ]TD)) (hFin : Finite (ψ.stabilizer x)) :
    letI := borel (ActualOriginalLiteralMomentOrbitSpace μ hμ c)
    ∃ P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c,
      P.H=ψ.stabilizer x ∧
      P.window.levelAnchor μ c P.center=x ∧
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨x,hx⟩∈P.openImage ∧
      (P.betaMeasure hω).restrict P.openImage=P.betaMeasure hω := by
  obtain ⟨P,hH,hX,hO⟩ := exists_actual_original_finite_regular_beta_window_packet hω μ hμ hmul c
    ⟨x,hx⟩ hFin hR
  exact ⟨P,hH,hX,hO,P.betaMeasure_supported hω⟩

variable [SecondCountableTopology M]

theorem raw_countable_cover_equals_literal_finite_regular_point_orbits
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    let P := ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c
    let R := actualOriginalFiniteRegularOrbitOpen hω μ hμ hmul c
    letI := borel Q
    ∃ I : Set P,I.Countable ∧
      (⋃ W∈I,(W.openImage:Set Q))=
        {q | ∃ (x : M) (hx : μ x=c),
          actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨x,hx⟩=q ∧
          Surjective (mfderiv IS Iμ μ x : ES→L[ℝ]TD) ∧ Finite (ψ.stabilizer x)} ∧
      ∃! ν : Measure R,∀ (W : P) (B : Set Q),MeasurableSet B →
        (Measure.map (Subtype.val : R→Q) ν) (B ∩ (W.openImage:Set Q))=W.betaMeasure hω B := by
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  let R := actualOriginalFiniteRegularOrbitOpen hω μ hμ hmul c
  letI : MeasurableSpace Q := borel Q
  obtain ⟨I,hI,hCov,ν,hν,hUnique⟩ := actual_original_finite_regular_orbit_beta_countable_cover_and_measure
    hω μ hμ hmul c
  refine ⟨I,hI,hCov.trans ?_,ν,?_,fun ν' hν'=>hUnique ν' ?_⟩
  · ext q
    constructor
    · rintro ⟨z,he,hR,hF⟩
      exact ⟨z.val,z.property,he,hR,hF⟩
    · rintro ⟨x,hx,he,hR,hF⟩
      exact ⟨⟨x,hx⟩,he,hR,hF⟩
  · intro W B hB
    have h := congrArg (fun σ : Measure Q=>σ B) (hν W)
    rwa [Measure.restrict_apply hB] at h
  · intro W
    ext B hB
    rw [Measure.restrict_apply hB]
    exact hν' W B hB

theorem raw_whole_original_level_only_if_finite_and_regular
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD)
    (hAll : ∀ x : M,μ x=c →
      Surjective (mfderiv IS Iμ μ x : ES→L[ℝ]TD) ∧ Finite (ψ.stabilizer x)) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI := borel Q
    ∃! ν : Measure Q,∀ P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c,
      ν.restrict P.openImage=P.betaMeasure hω :=
  actual_original_beta_measure_on_everywhere_finite_regular_level hω μ hμ hmul c
    (fun z=>hAll z.val z.property)

#print axioms raw_actual_finite_regular_point_has_native_beta_packet
#print axioms raw_countable_cover_equals_literal_finite_regular_point_orbits
#print axioms raw_whole_original_level_only_if_finite_and_regular
end CannasHarness.Smooth.Ch30ActualFiniteRegularBetaMeasure.Independent
