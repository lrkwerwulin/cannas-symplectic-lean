import CannasHarness.Chapter30ActualRegularCompactOrbitStabilizerFinite
import CannasHarness.Chapter30ActualFiniteRegularOrbitBetaMeasure

/-! Remove the separate finite stabilizer input from the native
packet and Borel cover of the original regular orbit open, and
from the whole quotient at a regular value. Compactness and
Hausdorff hypotheses remain; no reduced-volume claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualRegularStabilizerFinite
open Ch30ActualFiniteRegularBetaMeasure Ch30ActualBetaBorelGluing Ch30ActualCrossWindow
open Ch30ActualSliceLevelAtlas Ch30ActualLiteralImageLevelOrbitQuotient

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

def actualOriginalRegularOrbitSet
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD) :
    Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  {q | ∃ z : ActualNativeFixedLevel μ c,
    actualOriginalLiteralFixedLevelOrbitClass μ hμ c z=q ∧
      Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD)}

variable [IsManifold 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [T2Space M]

theorem actual_original_finite_regular_orbit_set_eq_regular
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD) :
    actualOriginalFiniteRegularOrbitSet μ hμ c=actualOriginalRegularOrbitSet μ hμ c := by
  ext q
  constructor
  · rintro ⟨z,hz,hR,_⟩
    exact ⟨z,hz,hR⟩
  · rintro ⟨z,hz,hR⟩
    exact ⟨z,hz,hR,actual_original_regular_stabilizer_is_finite μ hμ z.val hR⟩

variable [T2Space G]

theorem exists_actual_original_regular_beta_window_packet
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (c : TD) (z : ActualNativeFixedLevel μ c)
    (hR : Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD)) :
    ∃ P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c,
      P.H=ψ.stabilizer z.val ∧ P.window.levelAnchor μ c P.center=z.val ∧
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c z∈P.openImage :=
  exists_actual_original_finite_regular_beta_window_packet hω μ hμ hmul c z
    (actual_original_regular_stabilizer_is_finite μ hμ z.val hR) hR

def actualOriginalRegularOrbitOpen
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD) :
    Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  actualOriginalFiniteRegularOrbitOpen hω μ hμ hmul c

theorem actual_original_regular_orbit_open_carrier_eq
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD) :
    (actualOriginalRegularOrbitOpen hω μ hμ hmul c:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))=
      actualOriginalRegularOrbitSet μ hμ c :=
  actual_original_finite_regular_orbit_set_eq_regular μ hμ c

theorem actual_original_regular_orbit_beta_countable_cover_and_measure [SecondCountableTopology M]
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    let R := actualOriginalRegularOrbitOpen hω μ hμ hmul c
    let P := ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c
    letI := borel Q
    ∃ I : Set P,I.Countable ∧ (⋃ W∈I,(W.openImage:Set Q))=actualOriginalRegularOrbitSet μ hμ c ∧
      ∃! ν : Measure R,∀ W : P,(Measure.map (Subtype.val : R→Q) ν).restrict W.openImage=
        W.betaMeasure hω := by
  obtain ⟨I,hI,hU,h⟩ := actual_original_finite_regular_orbit_beta_countable_cover_and_measure hω μ hμ hmul c
  exact ⟨I,hI,hU.trans (actual_original_regular_orbit_open_carrier_eq hω μ hμ hmul c),h⟩

/-- No finite-stabilizer hypothesis is needed for a regular
value of the original compact Hamiltonian action. -/
theorem actual_original_beta_measure_at_regular_value [SecondCountableTopology M]
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD)
    (hAll : ∀ z : ActualNativeFixedLevel μ c,Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD)) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI := borel Q
    ∃! ν : Measure Q,∀ P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c,
      ν.restrict P.openImage=P.betaMeasure hω :=
  actual_original_beta_measure_on_everywhere_finite_regular_level hω μ hμ hmul c
    (fun z=>⟨hAll z,actual_original_regular_stabilizer_is_finite μ hμ z.val (hAll z)⟩)

#print axioms actualOriginalRegularOrbitSet
#print axioms actual_original_finite_regular_orbit_set_eq_regular
#print axioms exists_actual_original_regular_beta_window_packet
#print axioms actualOriginalRegularOrbitOpen
#print axioms actual_original_regular_orbit_open_carrier_eq
#print axioms actual_original_regular_orbit_beta_countable_cover_and_measure
#print axioms actual_original_beta_measure_at_regular_value
end CannasHarness.Smooth.Ch30ActualRegularStabilizerFinite
