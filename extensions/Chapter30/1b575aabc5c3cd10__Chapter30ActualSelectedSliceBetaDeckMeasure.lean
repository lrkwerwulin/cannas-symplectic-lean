import CannasHarness.Chapter30ActualRegularBandQuotientOwners
import CannasHarness.Chapter30ActualCountableBorelRestrictionUnion

/-! The actual selected prequotient beta measure restricts
by the exact original Borel slice condition and is invariant
under all elements of the literal full deck group whenever
the selected original set is saturated. The proof covers the
actual level by native chart pairs and uses signed native
measure transport, not an effective quotient model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualCoarseBetaAgreement Ch30ActualIsotropyBetaRefinement Ch30ActualReducedBeta
open Ch30ActualBetaBorelGluing
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.finiteModel
  ActualBookRegularSaturatedFootprint.topSlice ActualBookRegularSaturatedFootprint.chartSlice
  ActualBookRegularSaturatedFootprint.smoothSlice ActualBookRegularSaturatedFootprint.hausdorffSlice
  ActualBookRegularSaturatedFootprint.countableSlice ActualBookRegularSaturatedFootprint.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(CircleProductModel I→L[ℝ]ℝ)} (hμ : IsMomentMap ψ w μ)
  {p : M} (P : ActualBookRegularSaturatedFootprint ψ μ p) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => P.window.Level μ c
local notation "E" => ActualStandardLevelCoordinates P.model TD
local notation "H" => ψ.stabilizer p
local notation "j" => P.window.levelAnchor μ c

variable [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

theorem ActualBookRegularSaturatedFootprint.selectedBeta_restrict
    (hω : ψ.IsSymplectic w) (A B : Set M) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A⊆B) (hBP : B⊆P.openFootprint) :
    letI : MeasurableSpace L := borel L
    (P.selectedBeta hμ B c).restrict (j ⁻¹' A)=P.selectedBeta hμ A c := by
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  letI : SecondCountableTopology L :=
    Subtype.secondCountableTopology {x : P.slice | P.window.moment μ x=c}
  letI := P.window.levelChart μ c hμ hᵐ
  letI := P.window.levelIsManifold μ c hμ hᵐ
  let β := actualOriginalWindowBeta hω μ hμ hᵐ P.window c
  have hj := (P.window.levelAnchor_smooth μ c hμ hᵐ).continuous.measurable
  let σ := (P.selectedBeta hμ B c).restrict (j ⁻¹' A)
  let τ := P.selectedBeta hμ A c
  have h : σ.restrict (⊤:Opens L)=τ.restrict (⊤:Opens L) := by
    apply actual_Borel_agreement_on_entire_open
    intro x _
    let U : Opens L := ⟨(chartAt E x).source,(chartAt E x).open_source⟩
    obtain ⟨m,hE⟩ := actual_reduced_beta_model_even β x
    let a : RealCoordinates (2*m)≃L[ℝ]E :=
      (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin,hE])).toContinuousLinearEquiv
    have hM : MeasurableSet (U:Set L) := U.isOpen.measurableSet
    have hLocA := P.selectedBeta_on_chart hμ hω A hA (hAB.trans hBP) c a x U Subset.rfl
    have hLocB := P.selectedBeta_on_chart hμ hω B hB hBP c a x U Subset.rfl
    refine ⟨U,mem_chart_source E x,subset_univ _,?_⟩
    calc
      σ.restrict U=((P.selectedBeta hμ B c).restrict U).restrict (j ⁻¹' A) := by
        change ((P.selectedBeta hμ B c).restrict (j ⁻¹' A)).restrict U=_
        rw [Measure.restrict_restrict hM,Measure.restrict_restrict (hj hA),inter_comm]
      _=((actualBetaNativeWindowMeasure β a x U).restrict (j ⁻¹' B)).restrict (j ⁻¹' A) :=
        congrArg (fun ν : Measure L=>ν.restrict (j ⁻¹' A)) hLocB
      _=(actualBetaNativeWindowMeasure β a x U).restrict (j ⁻¹' A) := by
        rw [Measure.restrict_restrict (hj hA),inter_eq_left.mpr (preimage_mono hAB)]
      _=τ.restrict U := hLocA.symm
  simpa only [Opens.coe_top,Measure.restrict_univ] using h

theorem ActualBookRegularSaturatedFootprint.selectedBeta_deck_map
    (hω : ψ.IsSymplectic w) (A : Set M) (hA : MeasurableSet A) (hS : A⊆P.openFootprint)
    (hInv : actualCoareaSaturatedOriginalSet (ψ:=ψ) A) (k : H) :
    letI : MeasurableSpace L := borel L
    letI := P.window.deckLevelAction H μ hμ c P.deck
    Measure.map (fun z : L=>k•z) (P.selectedBeta hμ A c)=P.selectedBeta hμ A c := by
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  letI : SecondCountableTopology L :=
    Subtype.secondCountableTopology {x : P.slice | P.window.moment μ x=c}
  letI := P.window.levelChart μ c hμ hᵐ
  letI := P.window.levelIsManifold μ c hμ hᵐ
  letI := P.window.deckLevelAction H μ hμ c P.deck
  let β := actualOriginalWindowBeta hω μ hμ hᵐ P.window c
  have hSm := P.window.deckLevel_smooth H μ hμ c P.deck hᵐ P.smoothTranslate
  letI : ContinuousConstSMul H L := ⟨fun a=>(hSm a).continuous⟩
  let f : L≃ₜL := Homeomorph.smul k
  let C := j ⁻¹' A
  have hj := (P.window.levelAnchor_smooth μ c hμ hᵐ).continuous.measurable
  have hC : MeasurableSet C := hj hA
  have hCf : (f:L→L) ⁻¹' C=C := by
    ext x
    change P.window.levelAnchor μ c (k•x)∈A ↔ P.window.levelAnchor μ c x∈A
    rw [P.window.deck_level_anchor_equivariant H μ hμ c P.deck]
    exact actual_coarea_original_saturation_action_mem_iff A hInv k.val (j x)
  let σ := P.selectedBeta hμ A c
  have h : (Measure.map f σ).restrict (⊤:Opens L)=σ.restrict (⊤:Opens L) := by
    apply actual_Borel_agreement_on_entire_open
    intro y _
    let x := f.symm y
    let V : Opens L := ⟨(chartAt E x).source ∩ f ⁻¹' (chartAt E y).source,
      (chartAt E x).open_source.inter ((chartAt E y).open_source.preimage f.continuous)⟩
    let U : Opens L := ⟨f '' (V:Set L),f.isOpenMap _ V.isOpen⟩
    have hxy : f x=y := f.apply_symm_apply y
    have hV : (V:Set L)⊆(chartAt E x).source := inter_subset_left
    have hU : (U:Set L)⊆(chartAt E y).source := by
      rintro _ ⟨z,hz,rfl⟩
      exact hz.2
    have hP : (f:L→L) ⁻¹' (U:Set L)=V := preimage_image_eq _ f.injective
    have hyC : f x∈(chartAt E y).source := by rw [hxy]; exact mem_chart_source E y
    have hy : y∈U := ⟨x,⟨mem_chart_source E x,hyC⟩,hxy⟩
    obtain ⟨m,hE⟩ := actual_reduced_beta_model_even β x
    let a : RealCoordinates (2*m)≃L[ℝ]E :=
      (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin,hE])).toContinuousLinearEquiv
    let νV := actualBetaNativeWindowMeasure β a x V
    let νU := actualBetaNativeWindowMeasure β a y U
    have hβ : Form.pullback (f:L→L) β.form=β.form :=
      actual_original_level_deck_preserves_signed_beta P.window H P.deck μ hμ c hω hᵐ P.smoothTranslate k
    have hTransport : Measure.map f νV=νU :=
      actual_beta_native_window_measure_transport β β a a x y f (hSm k) f.injective hβ V U hV hU rfl
    have hLV : σ.restrict V=νV.restrict C := P.selectedBeta_on_chart hμ hω A hA hS c a x V hV
    have hLU : σ.restrict U=νU.restrict C := P.selectedBeta_on_chart hμ hω A hA hS c a y U hU
    refine ⟨U,hy,subset_univ _,?_⟩
    calc
      (Measure.map f σ).restrict U=Measure.map f (σ.restrict V) := by
        rw [Measure.restrict_map f.continuous.measurable U.isOpen.measurableSet,hP]
      _=Measure.map f (νV.restrict C) := congrArg (Measure.map f) hLV
      _=(Measure.map f νV).restrict C := by rw [Measure.restrict_map f.continuous.measurable hC,hCf]
      _=νU.restrict C := congrArg (fun ν : Measure L=>ν.restrict C) hTransport
      _=σ.restrict U := hLU.symm
  change Measure.map (f:L→L) σ=σ
  simpa only [Opens.coe_top,Measure.restrict_univ] using h

/-- Form preservation yields the exact image mass needed by
the coset-sheet comparison, including the full deck action. -/
theorem ActualBookRegularSaturatedFootprint.selectedBeta_deck_image
    (hω : ψ.IsSymplectic w) (A : Set M) (hA : MeasurableSet A) (hS : A⊆P.openFootprint)
    (hInv : actualCoareaSaturatedOriginalSet (ψ:=ψ) A) (k : H) (B : Set L) :
    letI : MeasurableSpace L := borel L
    letI := P.window.deckLevelAction H μ hμ c P.deck
    P.selectedBeta hμ A c ((fun z : L=>k•z) '' B)=P.selectedBeta hμ A c B := by
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  letI := P.window.levelChart μ c hμ hᵐ
  letI := P.window.deckLevelAction H μ hμ c P.deck
  have hSm := P.window.deckLevel_smooth H μ hμ c P.deck hᵐ P.smoothTranslate
  letI : ContinuousConstSMul H L := ⟨fun a=>(hSm a).continuous⟩
  let f : L≃ₜL := Homeomorph.smul k
  let σ := P.selectedBeta hμ A c
  have hmap : Measure.map f σ=σ := P.selectedBeta_deck_map hμ c hω A hA hS hInv k
  have hf : MeasurableEmbedding (f:L→L) := f.toMeasurableEquiv.measurableEmbedding
  change σ (f '' B)=σ B
  calc
    σ (f '' B)=(Measure.map f σ) (f '' B) := congrArg (fun ν : Measure L=>ν (f '' B)) hmap.symm
    _=σ B := by rw [hf.map_apply,preimage_image_eq _ hf.injective]

#print axioms ActualBookRegularSaturatedFootprint.selectedBeta_restrict
#print axioms ActualBookRegularSaturatedFootprint.selectedBeta_deck_map
#print axioms ActualBookRegularSaturatedFootprint.selectedBeta_deck_image
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
