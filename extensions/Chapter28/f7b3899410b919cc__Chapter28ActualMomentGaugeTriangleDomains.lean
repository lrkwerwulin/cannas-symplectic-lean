import CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualMomentGaugeTriangleDomains
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualNativeMarkedTripleTransition
open CannasHarness.Chapter28ActualStockFullGaugeTriple
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle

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
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold Iɢ ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

variable {E₀ E₁ E₂ M₀ M₁ M₂:Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
local notation "J₀" => 𝓘(ℝ,E₀)
local notation "J₁" => 𝓘(ℝ,E₁)
local notation "J₂" => 𝓘(ℝ,E₂)

/-- For literally composed original maps no independent
comparison hypothesis is needed. The genuine triple source then
equals the whole successive source; it is not narrowed by an
additional direct-source condition. -/
theorem exists_actualOriginalStockMomentGaugeTriangle_composed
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
    (hb₀₁:∀g:G,∀q∈b₀₁.source,ψ₀.action g q∈b₀₁.source ∧ b₀₁ (ψ₀.action g q)=ψ₁.action g (b₀₁ q))
    (hb₁₂:∀g:G,∀q∈b₁₂.source,ψ₁.action g q∈b₁₂.source ∧ b₁₂ (ψ₁.action g q)=ψ₂.action g (b₁₂ q))
    (hμ₀₁:∀q∈b₀₁.source,μ₁ (b₀₁ q)=μ₀ q)
    (hμ₁₂:∀q∈b₁₂.source,μ₂ (b₁₂ q)=μ₁ q)
    (hCenter₀₁:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ₀ (A₀.nativeChart (1,0)) ξ=μ₁ (A₁.nativeChart (1,0)) ξ)
    (hCenter₁₂:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ₁ (A₁.nativeChart (1,0)) ξ=μ₂ (A₂.nativeChart (1,0)) ξ) :
    let t₀₁ := actualNativeMarkedTransition A₀.nativeChart b₀₁ A₁.nativeChart
    let t₁₂ := actualNativeMarkedTransition A₁.nativeChart b₁₂ A₂.nativeChart
    let t₀₂ := actualNativeMarkedTransition A₀.nativeChart (b₀₁.trans b₁₂) A₂.nativeChart
    (actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂:Set X)=actualSuccessiveNativeOverlap t₀₁ t₁₂ ∧
    Nonempty (ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ (μ₀∘A₀.nativeChart) (μ₁∘A₁.nativeChart)) := by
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
  have hS : MapsTo id (actualSuccessiveNativeOverlap t₀₁ t₁₂) t₀₂.source :=
    (actualMarkedSuccessiveOverlap_comp A₀.nativeChart A₁.nativeChart A₂.nativeChart b₀₁ b₁₂).1
  refine ⟨Subset.antisymm inter_subset_left (fun _ hx↦⟨hx,hS hx⟩),?_⟩
  exact exists_actualOriginalStockMomentGaugeTriangle_ofComparisons ψ₀ μ₀ ψ₁ μ₁ ψ₂ μ₂ hInv₀ hInv₁
    B R H χ hMark A₀ A₁ A₂ b₀₁ b₁₂ b hb₀₁ hb₁₂ hb hμ₀₁ hμ₁₂ hμ (fun _ _↦rfl) hCenter₀₁ hCenter₁₂

variable [FiniteDimensional ℝ E₀] [IsManifold 𝓘(ℝ,E₀) ∞ M₀]

/-- The same-original Hamiltonian case uses the native identity
everywhere, hence has no independent map agreement assumption.
The domain is exactly the inverse images of the other two actual
chart targets inside the first original source. -/
theorem exists_actualSameHamiltonianStockMomentGaugeTriangle
    (ψ:SmoothAction Dɢ G E₀ M₀) (η:SymplecticForm E₀ M₀) (μ:M₀→V) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A₀ A₁ A₂:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (hCenter₀₁:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A₀.nativeChart (1,0)) ξ=μ (A₁.nativeChart (1,0)) ξ)
    (hCenter₁₂:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A₁.nativeChart (1,0)) ξ=μ (A₂.nativeChart (1,0)) ξ) :
    let b : PartialDiffeomorph J₀ J₀ M₀ M₀ ∞ := actualNativeIdentityComparison
    let t₀₁ := actualNativeMarkedTransition A₀.nativeChart b A₁.nativeChart
    let t₁₂ := actualNativeMarkedTransition A₁.nativeChart b A₂.nativeChart
    let t₀₂ := actualNativeMarkedTransition A₀.nativeChart b A₂.nativeChart
    (actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂:Set X)=
      A₀.nativeChart.source∩A₀.nativeChart ⁻¹' (A₁.nativeChart.target∩A₂.nativeChart.target) ∧
    Nonempty (ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ (μ∘A₀.nativeChart) (μ∘A₁.nativeChart)) := by
  intro b t₀₁ t₁₂ t₀₂
  have hb (g:G) (q:M₀) (_hq:q∈b.source) :
      ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q) := ⟨mem_univ _,rfl⟩
  have hm (q:M₀) (_hq:q∈b.source) : μ (b q)=μ q := rfl
  have hInv := actualOriginalMoment_invariant_of_abelian ψ η μ hμ
  refine ⟨?_,exists_actualOriginalStockMomentGaugeTriangle_ofComparisons ψ μ ψ μ ψ μ hInv hInv
    B R H χ hMark A₀ A₁ A₂ b b b hb hb hb hm hm hm (fun _ _↦rfl) hCenter₀₁ hCenter₁₂⟩
  ext x
  have hh := actualSameOriginalTripleOverlap A₀.nativeChart A₁.nativeChart A₂.nativeChart x
  constructor
  · intro hx
    exact hh.1.mp hx.1
  · intro hx
    have ht := hh.1.mpr hx
    exact ⟨ht,(hh.2 ht).1⟩

#print axioms exists_actualOriginalStockMomentGaugeTriangle_composed
#print axioms exists_actualSameHamiltonianStockMomentGaugeTriangle
end CannasHarness.Chapter28ActualMomentGaugeTriangleDomains
