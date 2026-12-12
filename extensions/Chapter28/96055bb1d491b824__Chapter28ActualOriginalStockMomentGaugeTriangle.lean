import CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
import CannasHarness.Chapter28ActualStockGaugeAttainedMoment

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualNativeMarkedTripleTransition
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualOriginalCalibratedStockGauge
open CannasHarness.Chapter28ActualStockGaugeAttainedMoment
open CannasHarness.Chapter28ActualStockFullGaugeTriple
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold Iɢ ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

/-- An actual native gauge and its very same continuous physical
moment representative, keeping their pullback identity as data. -/
structure ActualOriginalStockMomentGaugeArrow (δ:T) (m:X→V) where
  native : actualStockGaugeOpen δ→P
  native_property : ActualStockPairGauge δ native
  down : actualStockGaugePairMomentImage δ m→P
  downstairs : ActualStockMomentGaugeDescends δ m native down

/-- All three actual arrows, rather than unrelated functions on
an intersection. The original native chart composition is
retained separately from the downstairs whole-torus cocycle. -/
structure ActualOriginalStockMomentGaugeTriangle (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V) where
  first : ActualOriginalStockMomentGaugeArrow t₀₁ m₀
  middle : ActualOriginalStockMomentGaugeArrow t₁₂ m₁
  direct : ActualOriginalStockMomentGaugeArrow t₀₂ m₀
  maps_comp : EqOn t₀₂ (t₁₂∘t₀₁) (actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂:Set X)
  cocycle : ActualStockMomentGaugeCocycle t₀₁ t₁₂ t₀₂ m₀ m₁ first.down middle.down direct.down

variable [DecidableEq I]
variable {E₀ E₁ E₂ M₀ M₁ M₂:Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
local notation "J₀" => 𝓘(ℝ,E₀)
local notation "J₁" => 𝓘(ℝ,E₁)
local notation "J₂" => 𝓘(ℝ,E₂)

theorem exists_actualOriginalStockMomentGaugeArrow
    (ψ₀:SmoothAction Dɢ G E₀ M₀) (μ₀:M₀→V)
    (hInv₀:∀g:G,∀q:M₀,μ₀ (ψ₀.action g q)=μ₀ q)
    (ψ₁:SmoothAction Dɢ G E₁ M₁) (μ₁:M₁→V)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A₀:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₀ μ₀)
    (A₁:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₁ μ₁)
    (b:PartialDiffeomorph J₀ J₁ M₀ M₁ ∞)
    (hb:∀g:G,∀q∈b.source,ψ₀.action g q∈b.source ∧ b (ψ₀.action g q)=ψ₁.action g (b q))
    (hbμ:∀q∈b.source,μ₁ (b q)=μ₀ q)
    (hCenter:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ₀ (A₀.nativeChart (1,0)) ξ=μ₁ (A₁.nativeChart (1,0)) ξ) :
    let δ := actualNativeMarkedTransition A₀.nativeChart b A₁.nativeChart
    Nonempty (ActualOriginalStockMomentGaugeArrow δ (μ₀∘A₀.nativeChart)) := by
  intro δ
  obtain ⟨g,hg⟩ := exists_actualOriginalCalibratedStockGauge_ofInvariant ψ₀ μ₀ hInv₀ ψ₁ μ₁
    B R H χ hMark A₀ A₁ b hb hbμ hCenter
  have hs : δ.source⊆A₀.nativeChart.source := fun x hx↦
    ((actualNativeMarkedTransition_source A₀.nativeChart b A₁.nativeChart x).mp hx).1
  have hAct (a:P) (x:X) (hx:x∈δ.source) : actualStockOverlapPairAction a x∈δ.source :=
    (actualStockAffineOverlap_pairAction ψ₀ μ₀ ψ₁ μ₁ B R H χ hMark A₀ A₁ b hb a x hx).1
  obtain ⟨k,hk,hkEq⟩ := exists_actualStockGaugeOnAttainedMoment ψ₀ μ₀ hInv₀ B R H χ hMark A₀ δ hs hAct g hg.pair
  exact ⟨⟨g,hg.pair,k,hk,hkEq⟩⟩

/-- Three actual normalized original chart windows with one
physical stock marking. The independent direct comparison must
agree with the composed original comparisons where both are
defined, a separate condition from the physical overlap's
attained-image identity. Under this condition the fully descended
gauge really is a whole-torus cocycle on the three-image
intersection, including all collapsed points. -/
theorem exists_actualOriginalStockMomentGaugeTriangle_ofComparisons
    (ψ₀:SmoothAction Dɢ G E₀ M₀) (μ₀:M₀→V)
    (ψ₁:SmoothAction Dɢ G E₁ M₁) (μ₁:M₁→V)
    (ψ₂:SmoothAction Dɢ G E₂ M₂) (μ₂:M₂→V)
    (hInv₀:∀g:G,∀q:M₀,μ₀ (ψ₀.action g q)=μ₀ q)
    (hInv₁:∀g:G,∀q:M₁,μ₁ (ψ₁.action g q)=μ₁ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A₀:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₀ μ₀)
    (A₁:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₁ μ₁)
    (A₂:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₂ μ₂)
    (b₀₁:PartialDiffeomorph J₀ J₁ M₀ M₁ ∞) (b₁₂:PartialDiffeomorph J₁ J₂ M₁ M₂ ∞)
    (b₀₂:PartialDiffeomorph J₀ J₂ M₀ M₂ ∞)
    (hb₀₁:∀g:G,∀q∈b₀₁.source,ψ₀.action g q∈b₀₁.source ∧ b₀₁ (ψ₀.action g q)=ψ₁.action g (b₀₁ q))
    (hb₁₂:∀g:G,∀q∈b₁₂.source,ψ₁.action g q∈b₁₂.source ∧ b₁₂ (ψ₁.action g q)=ψ₂.action g (b₁₂ q))
    (hb₀₂:∀g:G,∀q∈b₀₂.source,ψ₀.action g q∈b₀₂.source ∧ b₀₂ (ψ₀.action g q)=ψ₂.action g (b₀₂ q))
    (hμ₀₁:∀q∈b₀₁.source,μ₁ (b₀₁ q)=μ₀ q)
    (hμ₁₂:∀q∈b₁₂.source,μ₂ (b₁₂ q)=μ₁ q)
    (hμ₀₂:∀q∈b₀₂.source,μ₂ (b₀₂ q)=μ₀ q)
    (hComp:EqOn b₀₂ (b₁₂∘b₀₁) (b₀₂.source ∩ (b₀₁.trans b₁₂).source))
    (hCenter₀₁:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ₀ (A₀.nativeChart (1,0)) ξ=μ₁ (A₁.nativeChart (1,0)) ξ)
    (hCenter₁₂:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ₁ (A₁.nativeChart (1,0)) ξ=μ₂ (A₂.nativeChart (1,0)) ξ) :
    let t₀₁ := actualNativeMarkedTransition A₀.nativeChart b₀₁ A₁.nativeChart
    let t₁₂ := actualNativeMarkedTransition A₁.nativeChart b₁₂ A₂.nativeChart
    let t₀₂ := actualNativeMarkedTransition A₀.nativeChart b₀₂ A₂.nativeChart
    Nonempty (ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ (μ₀∘A₀.nativeChart) (μ₁∘A₁.nativeChart)) := by
  intro t₀₁ t₁₂ t₀₂
  let m₀ := μ₀∘A₀.nativeChart
  let m₁ := μ₁∘A₁.nativeChart
  obtain ⟨g₀₁⟩ := exists_actualOriginalStockMomentGaugeArrow ψ₀ μ₀ hInv₀ ψ₁ μ₁ B R H χ hMark A₀ A₁ b₀₁
    hb₀₁ hμ₀₁ hCenter₀₁
  obtain ⟨g₁₂⟩ := exists_actualOriginalStockMomentGaugeArrow ψ₁ μ₁ hInv₁ ψ₂ μ₂ B R H χ hMark A₁ A₂ b₁₂
    hb₁₂ hμ₁₂ hCenter₁₂
  obtain ⟨g₀₂⟩ := exists_actualOriginalStockMomentGaugeArrow ψ₀ μ₀ hInv₀ ψ₂ μ₂ B R H χ hMark A₀ A₂ b₀₂
    hb₀₂ hμ₀₂ (fun i↦(hCenter₀₁ i).trans (hCenter₁₂ i))
  have hS₁₂ : t₁₂.source⊆A₁.nativeChart.source := fun x hx↦
    ((actualNativeMarkedTransition_source A₁.nativeChart b₁₂ A₂.nativeChart x).mp hx).1
  have hS₀₂ : t₀₂.source⊆A₀.nativeChart.source := fun x hx↦
    ((actualNativeMarkedTransition_source A₀.nativeChart b₀₂ A₂.nativeChart x).mp hx).1
  have hA₁₂ (a:P) (x:X) (hx:x∈t₁₂.source) : actualStockOverlapPairAction a x∈t₁₂.source :=
    (actualStockAffineOverlap_pairAction ψ₁ μ₁ ψ₂ μ₂ B R H χ hMark A₁ A₂ b₁₂ hb₁₂ a x hx).1
  have hA₀₂ (a:P) (x:X) (hx:x∈t₀₂.source) : actualStockOverlapPairAction a x∈t₀₂.source :=
    (actualStockAffineOverlap_pairAction ψ₀ μ₀ ψ₂ μ₂ B R H χ hMark A₀ A₂ b₀₂ hb₀₂ a x hx).1
  have hDom := actualStockGaugeTripleMomentImage_eq_fromOriginalCharts ψ₀ μ₀ ψ₁ μ₁ hInv₀ hInv₁ B R H χ hMark
    A₀ A₁ b₀₁ hμ₀₁ t₁₂ t₀₂ hS₁₂ hS₀₂ hA₁₂ hA₀₂
  have hM (x:X) (hx:x∈t₀₁.source) : m₁ (t₀₁ x)=m₀ x :=
    (actualStockMarkedTransition_physicalMoment A₀.nativeChart A₁.nativeChart b₀₁ μ₀ μ₁ hμ₀₁ x hx).2.2
  have hT : EqOn t₀₂ (t₁₂∘t₀₁) (actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂:Set X) :=
    (actualMarkedTripleOverlap_comp_of_comparisons A₀.nativeChart A₁.nativeChart A₂.nativeChart b₀₁ b₁₂ b₀₂ hComp).2
  refine ⟨⟨g₀₁,g₁₂,g₀₂,hT,?_⟩⟩
  exact actualStockPairGauge_fullCocycle_onMomentOverlap t₀₁ t₁₂ t₀₂ m₀ m₁ hDom hM hT
    g₀₁.native g₁₂.native g₀₂.native g₀₁.native_property g₁₂.native_property g₀₂.native_property
    g₀₁.down g₁₂.down g₀₂.down g₀₁.downstairs g₁₂.downstairs g₀₂.downstairs

#print axioms exists_actualOriginalStockMomentGaugeArrow
#print axioms exists_actualOriginalStockMomentGaugeTriangle_ofComparisons
end CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
