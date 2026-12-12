import CannasHarness.Chapter28ActualRepeatedComparisonGeneratingPotential

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualRepeatedComparisonGaugeTriangle
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockFullGaugeTriple
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualRepeatedComparisonGeneratingPotential

variable {I J N E F M P:Type} [Fintype I] [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "Fʸ" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "𝒫" => (L×C)
local notation "X" => (L×(Fʸ×W))
local notation "Iₓ" => 𝓘(ℝ,D×(Fʸ×W))
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(Fʸ×W)) X := prodChartedSpace D L (Fʸ×W) (Fʸ×W)

/-- The literal target-original set underlying the true triple
stock chart overlap. The initial and both successive chart
memberships are retained; an ambient moment value alone does not
silently imply the original points lie in the chart. -/
def actualRepeatedComparisonTripleChartDomain (ν:P→V) (O₀ O₁ O₂:Set V)
    (e₀ e₁ e₂:T) (A:PartialDiffeomorph Iₓ I₁ X P ∞) : Set P :=
  {q | q∈A.target ∧ ν q∈(O₀∩O₁)∩O₂ ∧
    actualRepeatedNativeComparison e₀ e₁ q∈A.target ∧
    actualRepeatedNativeComparison e₀ e₂ q∈A.target}

omit [Fintype N] in
/-- Exact equivalence between the actual stock triple source
and the common original value window with all true chart domains.
The triple-native composition is justified by actual cancellation. -/
theorem actualRepeatedComparison_tripleChartSource_iff
    (a:G→M→M) (b:G→P→P) (μ:M→V) (ν:P→V) (Ω:Form E M 2) (Λ:Form F P 2)
    (O₀ O₁ O₂:Set V) (e₀ e₁ e₂:T)
    (h₀:ActualNativeSaturatedComparison a b μ ν Ω Λ O₀ e₀)
    (h₁:ActualNativeSaturatedComparison a b μ ν Ω Λ O₁ e₁)
    (h₂:ActualNativeSaturatedComparison a b μ ν Ω Λ O₂ e₂)
    (A:PartialDiffeomorph Iₓ I₁ X P ∞) (x:X) :
    let B₀₁ := actualRepeatedNativeComparison e₀ e₁
    let B₁₂ := actualRepeatedNativeComparison e₁ e₂
    let B₀₂ := actualRepeatedNativeComparison e₀ e₂
    let t₀₁ := actualNativeMarkedTransition A B₀₁ A
    let t₁₂ := actualNativeMarkedTransition A B₁₂ A
    let t₀₂ := actualNativeMarkedTransition A B₀₂ A
    x∈(actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂:Set X) ↔
      x∈A.source ∧ A x∈actualRepeatedComparisonTripleChartDomain ν O₀ O₁ O₂ e₀ e₁ e₂ A := by
  intro B₀₁ B₁₂ B₀₂ t₀₁ t₁₂ t₀₂
  have hB₀₁ := actualRepeatedNativeComparison_saturated h₀ h₁
  have hB₁₂ := actualRepeatedNativeComparison_saturated h₁ h₂
  have hB₀₂ := actualRepeatedNativeComparison_saturated h₀ h₂
  obtain ⟨_,_,_,hComp⟩ := actualRepeatedNativeComparison_triple h₀ h₁ h₂
  constructor
  · intro hx
    obtain ⟨hxA,hxB,hxT⟩ := (actualNativeMarkedTransition_source A B₀₁ A x).mp hx.1.1
    obtain ⟨_,htB,_⟩ := (actualNativeMarkedTransition_source A B₁₂ A (t₀₁ x)).mp hx.1.2
    obtain ⟨_,_,h₂T⟩ := (actualNativeMarkedTransition_source A B₀₂ A x).mp hx.2
    have hAx : A (t₀₁ x)=B₀₁ (A x) := A.right_inv hxT
    have hμ₁ : ν (A (t₀₁ x))∈O₁∩O₂ := (hB₁₂.source_iff (A (t₀₁ x))).mp htB
    rw [hAx,show ν (B₀₁ (A x))=ν (A x) from hB₀₁.physical_moment _ hxB] at hμ₁
    exact ⟨hxA,A.map_source hxA,⟨(hB₀₁.source_iff (A x)).mp hxB,hμ₁.2⟩,hxT,h₂T⟩
  · rintro ⟨hxA,_,hxV,hxT₁,hxT₂⟩
    have hxB : A x∈B₀₁.source := (hB₀₁.source_iff (A x)).mpr hxV.1
    have hxB₂ : A x∈B₀₂.source := (hB₀₂.source_iff (A x)).mpr ⟨hxV.1.1,hxV.2⟩
    have hx01 : x∈t₀₁.source := (actualNativeMarkedTransition_source A B₀₁ A x).mpr ⟨hxA,hxB,hxT₁⟩
    have hx02 : x∈t₀₂.source := (actualNativeMarkedTransition_source A B₀₂ A x).mpr ⟨hxA,hxB₂,hxT₂⟩
    have hAx : A (t₀₁ x)=B₀₁ (A x) := A.right_inv hxT₁
    have hV : ν (A (t₀₁ x))∈O₁∩O₂ := by
      rw [hAx,show ν (B₀₁ (A x))=ν (A x) from hB₀₁.physical_moment _ hxB]
      exact ⟨hxV.1.2,hxV.2⟩
    have hT : B₁₂ (A (t₀₁ x))∈A.target := by
      have he : B₀₂ (A x)=B₁₂ (B₀₁ (A x)) := hComp hxV
      rw [hAx,←he]
      exact hxT₂
    have hx12 : t₀₁ x∈t₁₂.source := (actualNativeMarkedTransition_source A B₁₂ A (t₀₁ x)).mpr
      ⟨A.map_target hxT₁,(hB₁₂.source_iff (A (t₀₁ x))).mpr hV,hT⟩
    exact ⟨⟨hx01,hx12⟩,hx02⟩

omit [Fintype N] in
/-- Genuine attained triple moments, with an original witness in the
exact common chart domain. This is not the ambient window itself. -/
theorem actualRepeatedComparison_tripleStockAttainedImage
    (a:G→M→M) (b:G→P→P) (μ:M→V) (ν:P→V) (Ω:Form E M 2) (Λ:Form F P 2)
    (O₀ O₁ O₂:Set V) (e₀ e₁ e₂:T)
    (h₀:ActualNativeSaturatedComparison a b μ ν Ω Λ O₀ e₀)
    (h₁:ActualNativeSaturatedComparison a b μ ν Ω Λ O₁ e₁)
    (h₂:ActualNativeSaturatedComparison a b μ ν Ω Λ O₂ e₂)
    (A:PartialDiffeomorph Iₓ I₁ X P ∞) :
    let t₀₁ := actualNativeMarkedTransition A (actualRepeatedNativeComparison e₀ e₁) A
    let t₁₂ := actualNativeMarkedTransition A (actualRepeatedNativeComparison e₁ e₂) A
    let t₀₂ := actualNativeMarkedTransition A (actualRepeatedNativeComparison e₀ e₂) A
    actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ (ν∘A)=
      ν '' actualRepeatedComparisonTripleChartDomain ν O₀ O₁ O₂ e₀ e₁ e₂ A := by
  intro t₀₁ t₁₂ t₀₂
  have h := actualRepeatedComparison_tripleChartSource_iff a b μ ν Ω Λ O₀ O₁ O₂ e₀ e₁ e₂ h₀ h₁ h₂ A
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨A x,((h x).mp hx).2,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    have hyT : y∈A.target := hy.1
    have he : A (A.symm y)=y := A.right_inv hyT
    have hu : A (A.symm y)∈actualRepeatedComparisonTripleChartDomain ν O₀ O₁ O₂ e₀ e₁ e₂ A := by
      rwa [he]
    exact ⟨A.symm y,(h (A.symm y)).mpr ⟨A.map_target hyT,hu⟩,congrArg ν he⟩

variable [DecidableEq I] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- Three repeated time-one maps yield the real same-mark full-gauge
cocycle on the exact attained physical overlap. The composition
hypothesis of the earlier chart theorem is furnished here by the
native saturation and actual middle inverse cancellation. -/
theorem exists_actualRepeatedComparison_markedGaugeTriangle
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (φ:SmoothAction Dɢ G F P) (ζ:SymplecticForm F P) (ν:P→V) (hν:IsMomentMap φ ζ ν)
    (O₀ O₁ O₂:Set V) (e₀ e₁ e₂:T)
    (h₀:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₀ e₀)
    (h₁:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₁ e₁)
    (h₂:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₂ e₂)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart Fʸ B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 φ ν) :
    let B₀₁ := actualRepeatedNativeComparison e₀ e₁
    let B₁₂ := actualRepeatedNativeComparison e₁ e₂
    let B₀₂ := actualRepeatedNativeComparison e₀ e₂
    let t₀₁ := actualNativeMarkedTransition A.nativeChart B₀₁ A.nativeChart
    let t₁₂ := actualNativeMarkedTransition A.nativeChart B₁₂ A.nativeChart
    let t₀₂ := actualNativeMarkedTransition A.nativeChart B₀₂ A.nativeChart
    let m := ν∘A.nativeChart
    actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m m=
      ν '' actualRepeatedComparisonTripleChartDomain ν O₀ O₁ O₂ e₀ e₁ e₂ A.nativeChart ∧
    Nonempty (ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ m m) := by
  intro B₀₁ B₁₂ B₀₂ t₀₁ t₁₂ t₀₂ m
  have h₀₁ := actualRepeatedNativeComparison_saturated h₀ h₁
  have h₁₂ := actualRepeatedNativeComparison_saturated h₁ h₂
  have h₀₂ := actualRepeatedNativeComparison_saturated h₀ h₂
  obtain ⟨_,_,hDom,hComp⟩ := actualRepeatedNativeComparison_triple h₀ h₁ h₂
  have hComp' : EqOn B₀₂ (B₁₂∘B₀₁) (B₀₂.source∩(B₀₁.trans B₁₂).source) := by
    rw [hDom]
    exact hComp
  have hInv := actualOriginalMoment_invariant_of_abelian φ ζ ν hν
  have hT := exists_actualOriginalStockMomentGaugeTriangle_ofComparisons φ ν φ ν φ ν hInv hInv
    B R H χ hMark A A A B₀₁ B₁₂ B₀₂ h₀₁.action_source h₁₂.action_source h₀₂.action_source
    h₀₁.physical_moment h₁₂.physical_moment h₀₂.physical_moment hComp' (fun _↦rfl) (fun _↦rfl)
  have hs₁₂ : t₁₂.source⊆A.nativeChart.source := fun y hy↦
    ((actualNativeMarkedTransition_source A.nativeChart B₁₂ A.nativeChart y).mp hy).1
  have hs₀₂ : t₀₂.source⊆A.nativeChart.source := fun y hy↦
    ((actualNativeMarkedTransition_source A.nativeChart B₀₂ A.nativeChart y).mp hy).1
  have hA₁₂ (g:𝒫) (y:X) (hy:y∈t₁₂.source) : actualStockOverlapPairAction g y∈t₁₂.source :=
    (actualStockAffineOverlap_pairAction φ ν φ ν B R H χ hMark A A B₁₂ h₁₂.action_source g y hy).1
  have hA₀₂ (g:𝒫) (y:X) (hy:y∈t₀₂.source) : actualStockOverlapPairAction g y∈t₀₂.source :=
    (actualStockAffineOverlap_pairAction φ ν φ ν B R H χ hMark A A B₀₂ h₀₂.action_source g y hy).1
  have hI := actualStockGaugeTripleMomentImage_eq_fromOriginalCharts φ ν φ ν hInv hInv B R H χ hMark
    A A B₀₁ h₀₁.physical_moment t₁₂ t₀₂ hs₁₂ hs₀₂ hA₁₂ hA₀₂
  exact ⟨hI.symm.trans (actualRepeatedComparison_tripleStockAttainedImage ψ.action φ.action μ ν
    η.form ζ.form O₀ O₁ O₂ e₀ e₁ e₂ h₀ h₁ h₂ A.nativeChart),hT⟩

#print axioms actualRepeatedComparison_tripleChartSource_iff
#print axioms actualRepeatedComparison_tripleStockAttainedImage
#print axioms exists_actualRepeatedComparison_markedGaugeTriangle
end CannasHarness.Chapter28ActualRepeatedComparisonGaugeTriangle
