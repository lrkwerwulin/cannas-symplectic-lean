import CannasHarness.Chapter28ActualStockAxisPhaseCocycle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalSignedTriplePhase
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualNativeMarkedTripleTransition
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockAxisPhaseCocycle

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

variable {E₀ E₁ E₂ M₀ M₁ M₂:Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
local notation "J₀" => 𝓘(ℝ,E₀)
local notation "J₁" => 𝓘(ℝ,E₁)
local notation "J₂" => 𝓘(ℝ,E₂)
local notation "Mom" => fun (M:Type)↦(M→Dɢ→L[ℝ]ℝ)

/-- Three actual original normalized affine charts in the same
signed marked coordinates. Independently chosen original comparisons
are allowed only when their maps really agree on the common
composition domain. On the resulting exact triple overlap this
constructs smooth unit phases and their cocycle, including at every
vanishing point of the selected genuine active coordinate. -/
theorem exists_actualOriginalSignedTriplePhase_ofComparisons
    (ψ₀:SmoothAction Dɢ G E₀ M₀) (μ₀:Mom M₀)
    (ψ₁:SmoothAction Dɢ G E₁ M₁) (μ₁:Mom M₁)
    (ψ₂:SmoothAction Dɢ G E₂ M₂) (μ₂:Mom M₂)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A₀:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₀ μ₀) (A₁:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₁ μ₁) (A₂:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₂ μ₂)
    (b₀₁:PartialDiffeomorph J₀ J₁ M₀ M₁ ∞) (b₁₂:PartialDiffeomorph J₁ J₂ M₁ M₂ ∞)
    (b₀₂:PartialDiffeomorph J₀ J₂ M₀ M₂ ∞)
    (hb₀₁:∀g:G,∀q∈b₀₁.source,ψ₀.action g q∈b₀₁.source ∧ b₀₁ (ψ₀.action g q)=ψ₁.action g (b₀₁ q))
    (hb₁₂:∀g:G,∀q∈b₁₂.source,ψ₁.action g q∈b₁₂.source ∧ b₁₂ (ψ₁.action g q)=ψ₂.action g (b₁₂ q))
    (hb₀₂:∀g:G,∀q∈b₀₂.source,ψ₀.action g q∈b₀₂.source ∧ b₀₂ (ψ₀.action g q)=ψ₂.action g (b₀₂ q))
    (hμ₀₁:∀q∈b₀₁.source,μ₁ (b₀₁ q)=μ₀ q)
    (hμ₁₂:∀q∈b₁₂.source,μ₂ (b₁₂ q)=μ₁ q)
    (hμ₀₂:∀q∈b₀₂.source,μ₂ (b₀₂ q)=μ₀ q)
    (hComp:EqOn b₀₂ (b₁₂∘b₀₁) (b₀₂.source ∩ (b₀₁.trans b₁₂).source)) (i:I)
    (hCenter₀₁:let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ₀ (A₀.nativeChart (1,0)) ξ=μ₁ (A₁.nativeChart (1,0)) ξ)
    (hCenter₁₂:let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ₁ (A₁.nativeChart (1,0)) ξ=μ₂ (A₂.nativeChart (1,0)) ξ) :
    let t₀₁ := actualNativeMarkedTransition A₀.nativeChart b₀₁ A₁.nativeChart
    let t₁₂ := actualNativeMarkedTransition A₁.nativeChart b₁₂ A₂.nativeChart
    let t₀₂ := actualNativeMarkedTransition A₀.nativeChart b₀₂ A₂.nativeChart
    ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ i (actualSuccessiveNativeOverlap t₀₁ t₁₂ ∩ t₀₂.source) := by
  classical
  intro t₀₁ t₁₂ t₀₂
  have h₀₁ := actualStockAffineOverlap_selectedAxis_laws ψ₀ μ₀ ψ₁ μ₁ B R H χ hMark A₀ A₁ b₀₁ hb₀₁ hμ₀₁ i
    hCenter₀₁
  have h₁₂ := actualStockAffineOverlap_selectedAxis_laws ψ₁ μ₁ ψ₂ μ₂ B R H χ hMark A₁ A₂ b₁₂ hb₁₂ hμ₁₂ i
    hCenter₁₂
  have h₀₂ := actualStockAffineOverlap_selectedAxis_laws ψ₀ μ₀ ψ₂ μ₂ B R H χ hMark A₀ A₂ b₀₂ hb₀₂ hμ₀₂ i
    (hCenter₀₁.trans hCenter₁₂)
  have hE := (actualMarkedTripleOverlap_comp_of_comparisons A₀.nativeChart A₁.nativeChart A₂.nativeChart
    b₀₁ b₁₂ b₀₂ hComp).2
  apply exists_actualStockAxisTriplePhases t₀₁ t₁₂ t₀₂ i _ _ hE
  · intro t ht x hx a
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl
    · exact (h₀₁ x hx).1 a
    · exact (h₁₂ x hx).1 a
    · exact (h₀₂ x hx).1 a
  · intro t ht x hx
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl
    · exact (h₀₁ x hx).2
    · exact (h₁₂ x hx).2
    · exact (h₀₂ x hx).2

/-- Actual transition through a middle original chart with the
direct comparison chosen as the true composition. The common
domain is the entire successive overlap, not an extra intersection
introduced by assuming a third unrelated comparison. -/
theorem exists_actualOriginalSignedSuccessivePhase
    (ψ₀:SmoothAction Dɢ G E₀ M₀) (μ₀:Mom M₀)
    (ψ₁:SmoothAction Dɢ G E₁ M₁) (μ₁:Mom M₁)
    (ψ₂:SmoothAction Dɢ G E₂ M₂) (μ₂:Mom M₂)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A₀:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₀ μ₀) (A₁:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₁ μ₁) (A₂:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₂ μ₂)
    (b₀₁:PartialDiffeomorph J₀ J₁ M₀ M₁ ∞) (b₁₂:PartialDiffeomorph J₁ J₂ M₁ M₂ ∞)
    (hb₀₁:∀g:G,∀q∈b₀₁.source,ψ₀.action g q∈b₀₁.source ∧ b₀₁ (ψ₀.action g q)=ψ₁.action g (b₀₁ q))
    (hb₁₂:∀g:G,∀q∈b₁₂.source,ψ₁.action g q∈b₁₂.source ∧ b₁₂ (ψ₁.action g q)=ψ₂.action g (b₁₂ q))
    (hμ₀₁:∀q∈b₀₁.source,μ₁ (b₀₁ q)=μ₀ q)
    (hμ₁₂:∀q∈b₁₂.source,μ₂ (b₁₂ q)=μ₁ q) (i:I)
    (hCenter₀₁:let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ₀ (A₀.nativeChart (1,0)) ξ=μ₁ (A₁.nativeChart (1,0)) ξ)
    (hCenter₁₂:let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ₁ (A₁.nativeChart (1,0)) ξ=μ₂ (A₂.nativeChart (1,0)) ξ) :
    let t₀₁ := actualNativeMarkedTransition A₀.nativeChart b₀₁ A₁.nativeChart
    let t₁₂ := actualNativeMarkedTransition A₁.nativeChart b₁₂ A₂.nativeChart
    let t₀₂ := actualNativeMarkedTransition A₀.nativeChart (b₀₁.trans b₁₂) A₂.nativeChart
    ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ i (actualSuccessiveNativeOverlap t₀₁ t₁₂) := by
  intro t₀₁ t₁₂ t₀₂
  let b := b₀₁.trans b₁₂
  have hb (g:G) (q:M₀) (hq:q∈b.source) :
      ψ₀.action g q∈b.source ∧ b (ψ₀.action g q)=ψ₂.action g (b q) := by
    change q∈b₀₁.source ∧ b₀₁ q∈b₁₂.source at hq
    obtain ⟨h₀,he₀⟩ := hb₀₁ g q hq.1
    obtain ⟨h₁,he₁⟩ := hb₁₂ g (b₀₁ q) hq.2
    have ht : b₀₁ (ψ₀.action g q)∈b₁₂.source := he₀.symm ▸ h₁
    exact ⟨⟨h₀,ht⟩,(congrArg (b₁₂:M₁→M₂) he₀).trans he₁⟩
  have hμ (q:M₀) (hq:q∈b.source) : μ₂ (b q)=μ₀ q := by
    change q∈b₀₁.source ∧ b₀₁ q∈b₁₂.source at hq
    exact (hμ₁₂ (b₀₁ q) hq.2).trans (hμ₀₁ q hq.1)
  have hE : EqOn b (b₁₂∘b₀₁) (b.source∩(b₀₁.trans b₁₂).source) := fun _ _↦rfl
  have hC := exists_actualOriginalSignedTriplePhase_ofComparisons ψ₀ μ₀ ψ₁ μ₁ ψ₂ μ₂
    B R H χ hMark A₀ A₁ A₂ b₀₁ b₁₂ b hb₀₁ hb₁₂ hb hμ₀₁ hμ₁₂ hμ hE i hCenter₀₁ hCenter₁₂
  have hS := (actualMarkedSuccessiveOverlap_comp A₀.nativeChart A₁.nativeChart A₂.nativeChart b₀₁ b₁₂).1
  have hSub : actualSuccessiveNativeOverlap t₀₁ t₁₂⊆
      actualSuccessiveNativeOverlap t₀₁ t₁₂∩t₀₂.source := fun _ hx↦⟨hx,hS hx⟩
  exact hC.restrict (actualSuccessiveNativeOverlap_open t₀₁ t₁₂) hSub

/-- For three genuine normalized affine charts of the same original
system the comparisons are the actual identity. The domain is
stated directly in terms of the three original chart windows. -/
theorem exists_actualSameOriginalSignedTriplePhase
    (ψ:SmoothAction Dɢ G E₀ M₀) (μ:Mom M₀) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A₀ A₁ A₂:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ) (i:I)
    (hCenter₀₁:let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A₀.nativeChart (1,0)) ξ=μ (A₁.nativeChart (1,0)) ξ)
    (hCenter₁₂:let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A₁.nativeChart (1,0)) ξ=μ (A₂.nativeChart (1,0)) ξ) :
    let b : PartialDiffeomorph J₀ J₀ M₀ M₀ ∞ := actualNativeIdentityComparison
    let t₀₁ := actualNativeMarkedTransition A₀.nativeChart b A₁.nativeChart
    let t₁₂ := actualNativeMarkedTransition A₁.nativeChart b A₂.nativeChart
    let t₀₂ := actualNativeMarkedTransition A₀.nativeChart b A₂.nativeChart
    let U : Set X := A₀.nativeChart.source ∩ A₀.nativeChart ⁻¹' (A₁.nativeChart.target∩A₂.nativeChart.target)
    ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ i U := by
  intro b t₀₁ t₁₂ t₀₂ U
  have hb (g:G) (q:M₀) (_hq:q∈b.source) :
      ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q) := ⟨mem_univ _,rfl⟩
  have hμ (q:M₀) (_hq:q∈b.source) : μ (b q)=μ q := rfl
  have hCmp : EqOn b (b∘b) (b.source∩(b.trans b).source) := fun _ _↦rfl
  have hC := exists_actualOriginalSignedTriplePhase_ofComparisons ψ μ ψ μ ψ μ
    B R H χ hMark A₀ A₁ A₂ b b b hb hb hb hμ hμ hμ hCmp i hCenter₀₁ hCenter₁₂
  have hU : IsOpen U := A₀.nativeChart.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    A₀.nativeChart.open_source (A₁.nativeChart.open_target.inter A₂.nativeChart.open_target)
  apply hC.restrict hU
  intro x hx
  have hx' := (actualSameOriginalTripleOverlap A₀.nativeChart A₁.nativeChart A₂.nativeChart x).1.mpr hx
  exact ⟨hx',((actualSameOriginalTripleOverlap A₀.nativeChart A₁.nativeChart A₂.nativeChart x).2 hx').1⟩

#print axioms exists_actualOriginalSignedTriplePhase_ofComparisons
#print axioms exists_actualOriginalSignedSuccessivePhase
#print axioms exists_actualSameOriginalSignedTriplePhase
end CannasHarness.Chapter28ActualOriginalSignedTriplePhase
