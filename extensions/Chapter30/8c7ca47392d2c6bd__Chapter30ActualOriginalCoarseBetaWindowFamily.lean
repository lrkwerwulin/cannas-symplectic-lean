import CannasHarness.Chapter30ActualOriginalCoarseBetaWholeIntersection

/-! A heterogeneous family contains actual original phase/deck
windows, not prescribed measures. Each member constructs its
literal original quotient open and its true normalized beta
measure, supported on that open. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualBetaBorelGluing
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualCoarseBetaAgreement

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)

structure ActualOriginalCoarseBetaWindow (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD) where
  model : Type
  slice : Type
  [normedModel : NormedAddCommGroup model]
  [realModel : NormedSpace ℝ model]
  [finiteModel : FiniteDimensional ℝ model]
  [topSlice : TopologicalSpace slice]
  [chartSlice : ChartedSpace model slice]
  [smoothSlice : IsManifold 𝓘(ℝ,model) ∞ slice]
  [hausdorffSlice : T2Space slice]
  window : ActualNativeMomentWindow (D:=D) (E:=ES) ψ model slice
  H : Subgroup G
  [finiteH : Finite H]
  [actionH : MulAction H slice]
  deck : window.DeckCover H
  smoothTranslate : ∀ k : H,ContMDiff 𝓘(ℝ,model) 𝓘(ℝ,model) ∞ (fun x : slice=>k•x)
  center : window.Level μ c
  carrier : Opens (window.Level μ c)
  center_mem : center∈carrier
  chart_in :
    letI := window.levelChart μ c hμ hmul
    (carrier:Set (window.Level μ c))⊆(chartAt (ActualStandardLevelCoordinates model TD) center).source
  invariant :
    letI := window.deckLevelAction H μ hμ c deck
    ∀ (k : H) z,k•z∈carrier ↔ z∈carrier
  halfdim : ℕ
  frame : RealCoordinates (2*halfdim)≃L[ℝ]ActualStandardLevelCoordinates model TD

namespace ActualOriginalCoarseBetaWindow
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} {η : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(D→L[ℝ]ℝ)} {hμ : IsMomentMap ψ η μ}
  {hmul : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞ (fun t : G×G=>t.1*t.2)}
  {c : D→L[ℝ]ℝ}

variable (P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c)

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

def openImage : Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  actualOriginalCoarseBetaImage μ hμ c P.window P.carrier

def betaMeasure (hω : ψ.IsSymplectic η) :
    letI := borel (ActualOriginalLiteralMomentOrbitSpace μ hμ c)
    Measure (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  actualOriginalCoarseBetaMeasure hω μ hμ hmul c P.window P.H P.center P.carrier P.frame

theorem betaMeasure_supported (hω : ψ.IsSymplectic η) :
    letI := borel (ActualOriginalLiteralMomentOrbitSpace μ hμ c)
    (P.betaMeasure hω).restrict P.openImage=P.betaMeasure hω := by
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  let L := P.window.Level μ c
  letI := P.window.levelChart μ c hμ hmul
  letI := P.window.levelIsManifold μ c hμ hmul
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  obtain ⟨hp,ho⟩ := P.window.originalOrbitAnchor_continuous_open μ hμ c
  exact actual_normalized_beta_window_measure_supported_on_image (H:=P.H)
    (actualOriginalWindowBeta hω μ hμ hmul P.window c) P.frame P.center P.carrier
    (P.window.originalOrbitAnchor μ hμ c) hp ho

theorem betaMeasure_compatible [SecondCountableTopology M] (hω : ψ.IsSymplectic η)
    (P' : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI := borel Q
    (P.betaMeasure hω).restrict ((P.openImage:Set Q)∩(P'.openImage:Set Q)) =
      (P'.betaMeasure hω).restrict ((P.openImage:Set Q)∩(P'.openImage:Set Q)) := by
  exact (actual_original_coarse_beta_measures_agree_on_whole_intersection hω μ hμ hmul P.window P'.window
    P.H P'.H P.deck P'.deck P.smoothTranslate P'.smoothTranslate c P.center P'.center P.carrier P'.carrier
    P.chart_in P'.chart_in P.invariant P'.invariant P.frame P'.frame).1
end ActualOriginalCoarseBetaWindow

#print axioms ActualOriginalCoarseBetaWindow.openImage
#print axioms ActualOriginalCoarseBetaWindow.betaMeasure
#print axioms ActualOriginalCoarseBetaWindow.betaMeasure_supported
#print axioms ActualOriginalCoarseBetaWindow.betaMeasure_compatible
end CannasHarness.Smooth.Ch30ActualBetaBorelGluing
