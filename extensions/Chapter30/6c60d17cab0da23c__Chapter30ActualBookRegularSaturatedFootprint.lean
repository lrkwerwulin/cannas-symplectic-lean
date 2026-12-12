import CannasHarness.Chapter30ActualDeckInvariantSplitFootprint
import CannasHarness.Chapter30ActualRegularBookNativeFiniteOrbitWindow
import CannasHarness.Chapter30ActualOriginalWindowFiniteLevelAction
import CannasHarness.Chapter30ActualRegularCompactOrbitStabilizerFinite

/-! Produce the whole invariant footprint at every literal
regular point of the original momentum map. A finite subgroup,
orbit window, slice chart, fixed representative and split
containment are not hypotheses of the construction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30FiniteStabilizerChart Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow
open Ch30ActualRegularStabilizerFinite Ch30ActualFiniteLevelSliceAction
open Ch30IndependentUpstairsDensity

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ID" => 𝓘(ℝ,D)
local notation "Iμ" => 𝓘(ℝ,TD)

def actualBookOriginalRegularPointSet (μ : M→TD) : Set M :=
  {p | Surjective (mfderiv IS Iμ μ p : ES→L[ℝ]TD)}

structure ActualBookRegularSaturatedFootprint (ψ : SmoothAction D G ES M) (μ : M→TD)
    (p : M) where
  model : Type
  slice : Type
  [normedModel : NormedAddCommGroup model]
  [realModel : NormedSpace ℝ model]
  [finiteModel : FiniteDimensional ℝ model]
  [topSlice : TopologicalSpace slice]
  [chartSlice : ChartedSpace model slice]
  [smoothSlice : IsManifold 𝓘(ℝ,model) ∞ slice]
  [hausdorffSlice : T2Space slice]
  [countableSlice : SecondCountableTopology slice]
  window : ActualNativeMomentWindow ψ model slice
  [finiteH : Finite (ψ.stabilizer p)]
  [actionH : MulAction (ψ.stabilizer p) slice]
  deck : window.DeckCover (ψ.stabilizer p)
  smoothTranslate : ∀ k : ψ.stabilizer p,ContMDiff 𝓘(ℝ,model) 𝓘(ℝ,model) ∞ (fun x : slice=>k•x)
  center : slice
  anchor : window.slice center=p
  fixed : ∀ k : ψ.stabilizer p,k•center=center
  data : ActualDeckInvariantSplitFootprint window (ψ.stabilizer p) μ center
  regular : (data.footprint:Set M)⊆actualBookOriginalRegularPointSet (n:=n) μ

attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.finiteModel
  ActualBookRegularSaturatedFootprint.topSlice ActualBookRegularSaturatedFootprint.chartSlice
  ActualBookRegularSaturatedFootprint.smoothSlice ActualBookRegularSaturatedFootprint.hausdorffSlice
  ActualBookRegularSaturatedFootprint.countableSlice
  ActualBookRegularSaturatedFootprint.actionH

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} {μ : M→(D→L[ℝ]ℝ)} {p : M}

abbrev ActualBookRegularSaturatedFootprint.openFootprint
    (P : ActualBookRegularSaturatedFootprint ψ μ p) : Opens M := P.data.footprint

theorem ActualBookRegularSaturatedFootprint.center_mem
    (P : ActualBookRegularSaturatedFootprint ψ μ p) : p∈P.openFootprint := by
  exact (congrArg (fun z : M=>z∈P.openFootprint) P.anchor).mp P.data.center_ambient

variable [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
  {w : SymplecticForm (RealCoordinates (2*n)) M}

theorem exists_actual_book_regular_saturated_footprint
    (hμ : IsMomentMap ψ w μ) (p : M) (hR : p∈actualBookOriginalRegularPointSet (n:=n) μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    Nonempty (ActualBookRegularSaturatedFootprint ψ μ p) := by
  let H := ψ.stabilizer p
  have hFin : Finite H := actual_original_regular_stabilizer_is_finite μ hμ p hR
  letI : Finite H := hFin
  letI : Fintype H := Fintype.ofFinite H
  letI := actualBookRegularAction ψ
  obtain ⟨A,hA⟩ := exists_actual_book_regular_native_finite_orbit_window ψ w μ hμ p hR hmul
  letI := actualBookRegularSliceAction ψ p A
  obtain ⟨V,hV,hzV,W,hW,hO,hzW,_,hCov,hDiff⟩ := hA
  letI := actualRestrictedSliceAction H (V:Set A.slice) hV
  letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
  let aW : MulAction H W := actualRestrictedSliceAction H (W:Set V) hW
  letI := aW
  letI : IsManifold 𝓘(ℝ,A.normal) ∞ W := inferInstance
  let O : Opens M := ⟨_,hO⟩
  let q : G×W→O := actualSliceOrbitProjection (G:=G)
    (A.inclusion∘(Subtype.val : V→A.slice)) (W:Set V)
  let s : W→M := fun x=>A.inclusion x.val.val
  have hS (a : MulAction.stabilizer G p) : ContMDiff IS IS ∞ (fun x : M=>a.val•x) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨hSm,_⟩ := actual_original_window_finite_slice_action_data A hS V hV W hW
  let U : ActualNativeMomentWindow ψ A.normal W := ⟨O,s,q,hDiff,rfl⟩
  have hD : U.DeckCover H := hCov
  let u₀ : W := ⟨⟨A.origin,hzV⟩,hzW⟩
  have hAnchor : U.slice u₀=p := A.inclusion_origin
  have hHS : H≤ψ.stabilizer (U.slice u₀) := by rw [hAnchor]
  have hFix (a : H) : @SMul.smul H W aW.toSMul a u₀=u₀ :=
    U.deck_inclusion_fixed H hD u₀ H le_rfl hHS a
  letI : ContinuousConstSMul H W := ⟨fun a=>(hSm a).continuous⟩
  obtain ⟨a,ha,hFirst⟩ := exists_actual_coarea_slice_split_chart U μ hμ hmul u₀
  let P := actual_deck_invariant_split_footprint U H μ u₀ hD a ha hFirst hFix
  have hRall : (P.footprint:Set M)⊆actualBookOriginalRegularPointSet (n:=n) μ := by
    intro z hz
    rw [P.footprint_eq] at hz
    obtain ⟨v,_,rfl⟩ := hz
    have hLocal : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,A.normal)) IS ∞
        (fun t : G×W=>ψ.action t.1 (U.slice t.2)) :=
      (show U.ambient=(fun t : G×W=>ψ.action t.1 (U.slice t.2)) from funext U.ambient_apply) ▸
        U.ambient_localDiff
    change Surjective (mfderiv IS Iμ μ (U.ambient v) : ES→L[ℝ]TD)
    rw [U.ambient_apply]
    exact actual_original_moment_regular_on_native_phase_product ψ w μ hμ U.slice hLocal hmul v.1 v.2
  exact ⟨{
    model := A.normal
    slice := W
    normedModel := inferInstance
    realModel := inferInstance
    finiteModel := inferInstance
    topSlice := inferInstance
    chartSlice := inferInstance
    smoothSlice := inferInstance
    hausdorffSlice := inferInstance
    countableSlice := inferInstance
    window := U
    finiteH := hFin
    actionH := aW
    deck := hD
    smoothTranslate := hSm
    center := u₀
    anchor := hAnchor
    fixed := hFix
    data := P
    regular := hRall }⟩

#print axioms ActualBookRegularSaturatedFootprint.center_mem
#print axioms exists_actual_book_regular_saturated_footprint
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
