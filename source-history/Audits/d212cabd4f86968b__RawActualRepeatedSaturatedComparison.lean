import CannasHarness.Chapter28ActualRepeatedComparisonGaugeTriangle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Module
open scoped ContDiff Manifold Topology
namespace RawActualRepeatedSaturatedComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualRepeatedComparisonGaugeTriangle

variable {E F M P:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞

/-- Raw two-window entry using literally the known time-one
conjunction, not an input self-comparison, inverse theorem, or
gauge. Both original native Ω and physical moment survive. -/
theorem raw_twoModuloTimeOneWitnesses_exactOriginalSelfComparison
    {G V:Type} [TopologicalSpace V]
    (a:G→M→M) (b:G→P→P) (μ:M→V) (ν:P→V) (Ω:Form E M 2) (Λ:Form F P 2)
    (O₀ O₁:Set V) (e₀ e₁:T)
    (h₀:IsOpen O₀ ∧ e₀.source=μ ⁻¹' O₀ ∧ e₀.target=ν ⁻¹' O₀ ∧
      (∀g x,x∈e₀.source→a g x∈e₀.source ∧ e₀ (a g x)=b g (e₀ x)) ∧
      (∀g y,y∈e₀.target→b g y∈e₀.target) ∧
      ∀x∈e₀.source,ν (e₀ x)=μ x ∧ Form.pullback (e₀:M→P) Λ x=Ω x)
    (h₁:IsOpen O₁ ∧ e₁.source=μ ⁻¹' O₁ ∧ e₁.target=ν ⁻¹' O₁ ∧
      (∀g x,x∈e₁.source→a g x∈e₁.source ∧ e₁ (a g x)=b g (e₁ x)) ∧
      (∀g y,y∈e₁.target→b g y∈e₁.target) ∧
      ∀x∈e₁.source,ν (e₁ x)=μ x ∧ Form.pullback (e₁:M→P) Λ x=Ω x) :
    let f := e₀.symm.trans e₁
    f.source=ν ⁻¹' (O₀∩O₁) ∧ f.target=ν ⁻¹' (O₀∩O₁) ∧
    ∀y∈f.source,ν (f y)=ν y ∧ Form.pullback (f:P→P) Λ y=Λ y ∧
      ∀g:G,b g y∈f.source ∧ f (b g y)=b g (f y) := by
  intro f
  obtain ⟨hOp₀,hS₀,hT₀,hA₀,hB₀,hM₀⟩ := h₀
  obtain ⟨hOp₁,hS₁,hT₁,hA₁,hB₁,hM₁⟩ := h₁
  have g₀ := actualNativeSaturatedComparison_ofTimeOneData a b μ ν Ω Λ O₀ e₀ hOp₀ hS₀ hT₀ hA₀ hB₀ hM₀
  have g₁ := actualNativeSaturatedComparison_ofTimeOneData a b μ ν Ω Λ O₁ e₁ hOp₁ hS₁ hT₁ hA₁ hB₁ hM₁
  have hf := actualRepeatedNativeComparison_saturated g₀ g₁
  exact ⟨hf.source_eq,hf.target_eq,fun y hy↦⟨hf.physical_moment y hy,hf.physical_form y hy,
    fun g↦hf.action_source g y hy⟩⟩

local notation "I" => Fin 2
local notation "J" => Fin 1
local notation "N" => Fin 3
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "Fʸ" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "X" => (L×(Fʸ×W))
local notation "Iₓ" => 𝓘(ℝ,D×(Fʸ×W))
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(Fʸ×W)) X := prodChartedSpace D L (Fʸ×W) (Fʸ×W)
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- Complete two-active-slot marked product from three actual
repeat windows. The moment witnesses are in the exact true common
chart domain, and the three whole marked gauges satisfy the literal
multiplication law there. No composition is a separate hypothesis. -/
theorem raw_threeTimeOne_repeatGauge_originalPhysicalProduct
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
    let t₀₁ := actualNativeMarkedTransition A.nativeChart (actualRepeatedNativeComparison e₀ e₁) A.nativeChart
    let t₁₂ := actualNativeMarkedTransition A.nativeChart (actualRepeatedNativeComparison e₁ e₂) A.nativeChart
    let t₀₂ := actualNativeMarkedTransition A.nativeChart (actualRepeatedNativeComparison e₀ e₂) A.nativeChart
    let m := ν∘A.nativeChart
    let U := actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m m
    U=ν '' actualRepeatedComparisonTripleChartDomain ν O₀ O₁ O₂ e₀ e₁ e₂ A.nativeChart ∧
    ∃g:ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ m m,
      let h₀₁:U→G := actualStockOverlapPairMark B∘g.first.down∘actualStockMomentOverlap01 t₀₁ t₁₂ t₀₂ m m
      let h₁₂:U→G := actualStockOverlapPairMark B∘g.middle.down∘actualStockMomentOverlap12 t₀₁ t₁₂ t₀₂ m m
      let h₀₂:U→G := actualStockOverlapPairMark B∘g.direct.down∘actualStockMomentOverlap02 t₀₁ t₁₂ t₀₂ m m
      Continuous h₀₁ ∧ Continuous h₁₂ ∧ Continuous h₀₂ ∧ ∀q:U,h₀₂ q=h₁₂ q*h₀₁ q := by
  intro t₀₁ t₁₂ t₀₂ m U
  obtain ⟨hU,⟨g⟩⟩ := exists_actualRepeatedComparison_markedGaugeTriangle ψ η μ φ ζ ν hν
    O₀ O₁ O₂ e₀ e₁ e₂ h₀ h₁ h₂ B R H χ hMark A
  exact ⟨hU,g,g.cocycle.marked B⟩

#print axioms raw_twoModuloTimeOneWitnesses_exactOriginalSelfComparison
#print axioms raw_threeTimeOne_repeatGauge_originalPhysicalProduct
end RawActualRepeatedSaturatedComparison
