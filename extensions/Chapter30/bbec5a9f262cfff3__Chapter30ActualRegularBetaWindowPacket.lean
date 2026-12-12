import CannasHarness.Chapter30ActualOriginalCoarseBetaWindowFamily
import CannasHarness.Chapter30ActualRegularBookNativeFiniteOrbitWindow
import CannasHarness.Chapter30ActualOriginalWindowFiniteLevelAction

/-! At a genuine original regular level point with finite
stabilizer, construct—not assume—the actual native coarse beta
packet. Use the original phase/deck covering, the fixed unit
representative, and a genuinely invariant native chart-open. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteRegularBetaMeasure
open Ch30ActualBetaBorelGluing Ch30ActualCoarseBetaAgreement Ch30ActualCrossWindow
open Ch30FiniteStabilizerChart Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow
open Ch30ActualFiniteLevelSliceAction Ch30ActualSliceLevelAtlas Ch30ActualReducedBeta
open Ch30ActualLiteralImageLevelOrbitQuotient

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

theorem exists_actual_original_finite_regular_beta_window_packet
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (c : TD) (z : ActualNativeFixedLevel μ c) (hFin : Finite (ψ.stabilizer z.val))
    (hR : Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD)) :
    ∃ P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c,
      P.H=ψ.stabilizer z.val ∧ P.window.levelAnchor μ c P.center=z.val ∧
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c z∈P.openImage := by
  let p := z.val
  let H := ψ.stabilizer p
  letI : Finite H := hFin
  letI : Fintype H := Fintype.ofFinite H
  letI := actualBookRegularAction ψ
  obtain ⟨A,hA⟩ := exists_actual_book_regular_native_finite_orbit_window ψ η μ hμ p hR hmul
  letI := actualBookRegularSliceAction ψ p A
  obtain ⟨V,hV,hzV,W,hW,hO,hzW,_,hCov,hDiff⟩ := hA
  letI := actualRestrictedSliceAction H (V:Set A.slice) hV
  letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
  let aW : MulAction H W := actualRestrictedSliceAction H (W:Set V) hW
  letI := aW
  letI : IsManifold 𝓘(ℝ,A.normal) ∞ W := inferInstance
  let O : Opens M := ⟨_,hO⟩
  let Q : G×W→O := actualSliceOrbitProjection (G:=G)
    (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)
  let s : W→M := fun x=>A.inclusion x.val.val
  have hS (a : MulAction.stabilizer G p) : ContMDiff IS IS ∞ (fun x : M=>a.val•x) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨hSm,_⟩ := actual_original_window_finite_slice_action_data A hS V hV W hW
  let U : ActualNativeMomentWindow (D:=D) (E:=ES) ψ A.normal W :=
    ⟨O,s,Q,hDiff,rfl⟩
  have hD : U.DeckCover H := hCov
  let u₀ : W := ⟨⟨A.origin,hzV⟩,hzW⟩
  have hu₀ : U.slice u₀=p := A.inclusion_origin
  let L := U.Level μ c
  let x : L := ⟨u₀,by
    change μ (U.slice u₀)=c
    rw [hu₀]
    exact z.property⟩
  let K := ActualStandardLevelCoordinates A.normal TD
  letI := U.levelChart μ c hμ hmul
  letI : IsManifold 𝓘(ℝ,K) ∞ L := U.levelIsManifold μ c hμ hmul
  letI := U.deckLevelAction H μ hμ c hD
  have hHS : H≤ψ.stabilizer (U.slice u₀) := by rw [hu₀]
  have hFix (k : H) : k•x=x := by
    have he : @SMul.smul H W aW.toSMul k u₀=u₀ := U.deck_inclusion_fixed H hD u₀ H le_rfl hHS k
    exact U.deck_level_fixed_of_slice_fixed H μ hμ c hD k x he
  let B : Opens L := ⟨(chartAt K x).source,(chartAt K x).open_source⟩
  obtain ⟨V₀,hxV,hBV,hI⟩ := exists_actual_finite_fixed_open_shrink x hFix
    (fun k=>(U.deckLevel_smooth H μ hμ c hD hmul hSm k).continuous) B (mem_chart_source K x)
  let β := actualOriginalWindowBeta hω μ hμ hmul U c
  obtain ⟨m,hK⟩ := actual_reduced_beta_model_even β x
  let a : RealCoordinates (2*m)≃L[ℝ]K :=
    (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin,hK])).toContinuousLinearEquiv
  let P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c := {
    model := A.normal
    slice := W
    normedModel := inferInstance
    realModel := inferInstance
    finiteModel := inferInstance
    topSlice := inferInstance
    chartSlice := inferInstance
    smoothSlice := inferInstance
    hausdorffSlice := inferInstance
    window := U
    H := H
    finiteH := hFin
    actionH := aW
    deck := hD
    smoothTranslate := hSm
    center := x
    carrier := V₀
    center_mem := hxV
    chart_in := hBV
    invariant := hI
    halfdim := m
    frame := a }
  have e : U.originalOrbitAnchor μ hμ c x=actualOriginalLiteralFixedLevelOrbitClass μ hμ c z :=
    congrArg (actualOriginalLiteralFixedLevelOrbitClass μ hμ c) (Subtype.ext hu₀)
  exact ⟨P,rfl,hu₀,⟨x,hxV,e⟩⟩

#print axioms exists_actual_original_finite_regular_beta_window_packet
end CannasHarness.Smooth.Ch30ActualFiniteRegularBetaMeasure
