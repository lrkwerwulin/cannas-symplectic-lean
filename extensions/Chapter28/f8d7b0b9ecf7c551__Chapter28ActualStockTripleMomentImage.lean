import CannasHarness.Chapter28ActualStockFullGaugeTriple
import CannasHarness.Chapter28ActualStockGaugeMomentFibres

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualNativeMarkedTripleTransition
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockFullGaugeTriple
open CannasHarness.Chapter28ActualStockGaugeMomentFibres

variable {I J:Type} [Fintype I] [Fintype J]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

variable {V₀:Type}

/-- The actual moment image of one transition source. -/
def actualStockGaugePairMomentImage (t:T) (m:X→V₀) : Set V₀ := m '' t.source

/-- Actual attained values of the genuine triple overlap. This
definition does not identify it with a pairwise-image intersection. -/
def actualStockGaugeTripleMomentImage (t₀₁ t₁₂ t₀₂:T) (m:X→V₀) : Set V₀ :=
  m '' (actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂:Set X)

/-- The intersection of the three actually attained pairwise
moment images, using the physical moment in each source chart. -/
def actualStockGaugePairMomentIntersection (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V₀) : Set V₀ :=
  actualStockGaugePairMomentImage t₀₁ m₀ ∩
    (actualStockGaugePairMomentImage t₁₂ m₁ ∩ actualStockGaugePairMomentImage t₀₂ m₀)

theorem actualStockGaugeTripleMomentImage_subset
    (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V₀) (hM:∀x∈t₀₁.source,m₁ (t₀₁ x)=m₀ x) :
    actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ m₀⊆
      actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁ := by
  rintro ν ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx.1.1,rfl⟩,⟨t₀₁ x,hx.1.2,hM x hx.1.1⟩,⟨x,hx.2,rfl⟩⟩

theorem actualStockGaugeTripleMomentImage_eq_of_saturation
    (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V₀) (hM:∀x∈t₀₁.source,m₁ (t₀₁ x)=m₀ x)
    (h₀:∀x∈t₀₁.source,∀z∈t₀₂.source,m₀ x=m₀ z→x∈t₀₂.source)
    (h₁:∀x∈t₀₁.source,∀y∈t₁₂.source,m₁ (t₀₁ x)=m₁ y→t₀₁ x∈t₁₂.source) :
    actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ m₀=
      actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁ := by
  apply Subset.antisymm (actualStockGaugeTripleMomentImage_subset t₀₁ t₁₂ t₀₂ m₀ m₁ hM)
  rintro ν ⟨⟨x,hx,hxν⟩,⟨y,hy,hyν⟩,⟨z,hz,hzν⟩⟩
  have hT : t₀₁ x∈t₁₂.source := h₁ x hx y hy ((hM x hx).trans (hxν.trans hyν.symm))
  have hD := h₀ x hx z hz (hxν.trans hzν.symm)
  exact ⟨x,⟨⟨hx,hT⟩,hD⟩,hxν⟩

variable {E₀ E₁ M₀ M₁:Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
local notation "J₀" => 𝓘(ℝ,E₀)
local notation "J₁" => 𝓘(ℝ,E₁)

/-- Read both original source charts and the original comparison
action on the literal native overlap. The physical value in the
intermediate chart is the same original covector. -/
theorem actualStockMarkedTransition_physicalMoment
    (e₀:PartialDiffeomorph Iₓ J₀ X M₀ ∞) (e₁:PartialDiffeomorph Iₓ J₁ X M₁ ∞)
    (b:PartialDiffeomorph J₀ J₁ M₀ M₁ ∞) (μ₀:M₀→V₀) (μ₁:M₁→V₀)
    (hb:∀q∈b.source,μ₁ (b q)=μ₀ q) (x:X) :
    let δ := actualNativeMarkedTransition e₀ b e₁
    x∈δ.source→x∈e₀.source ∧ δ x∈e₁.source ∧ μ₁ (e₁ (δ x))=μ₀ (e₀ x) := by
  intro δ hx
  obtain ⟨h0,hb0,h1⟩ := (actualNativeMarkedTransition_source e₀ b e₁ x).mp hx
  have h2 : e₁ (δ x)=b (e₀ x) := e₁.right_inv h1
  exact ⟨h0,e₁.map_target h1,(congrArg μ₁ h2).trans (hb _ hb0)⟩

variable {N:Type} [Fintype N]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- Reverse inclusion on the actual same-mark charts: send the
middle witness to the first transition's image by their genuine
same original moment fibre orbit. Do the same from the direct
witness to the first witness in the first chart. Stability then
produces a point of the actual triple source. No equality of
comparison compositions is needed just for this image identity. -/
theorem actualStockGaugeTripleMomentImage_eq_fromOriginalCharts
    (ψ₀:SmoothAction Dɢ G E₀ M₀) (μ₀:M₀→V)
    (ψ₁:SmoothAction Dɢ G E₁ M₁) (μ₁:M₁→V)
    (hInv₀:∀g:G,∀q:M₀,μ₀ (ψ₀.action g q)=μ₀ q)
    (hInv₁:∀g:G,∀q:M₁,μ₁ (ψ₁.action g q)=μ₁ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A₀:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₀ μ₀)
    (A₁:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ₁ μ₁)
    (b₀₁:PartialDiffeomorph J₀ J₁ M₀ M₁ ∞) (hb:∀q∈b₀₁.source,μ₁ (b₀₁ q)=μ₀ q)
    (t₁₂ t₀₂:T) (hS₁₂:t₁₂.source⊆A₁.nativeChart.source) (hS₀₂:t₀₂.source⊆A₀.nativeChart.source)
    (hStable₁₂:∀a:P,∀x∈t₁₂.source,actualStockOverlapPairAction a x∈t₁₂.source)
    (hStable₀₂:∀a:P,∀x∈t₀₂.source,actualStockOverlapPairAction a x∈t₀₂.source) :
    let t₀₁ := actualNativeMarkedTransition A₀.nativeChart b₀₁ A₁.nativeChart
    let m₀ := μ₀∘A₀.nativeChart
    let m₁ := μ₁∘A₁.nativeChart
    actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ m₀=
      actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁ := by
  intro t₀₁ m₀ m₁
  have hM := actualStockMarkedTransition_physicalMoment A₀.nativeChart A₁.nativeChart b₀₁ μ₀ μ₁ hb
  apply actualStockGaugeTripleMomentImage_eq_of_saturation t₀₁ t₁₂ t₀₂ m₀ m₁
    (fun x hx↦(hM x hx).2.2)
  · intro x hx z hz he
    obtain ⟨a,ha⟩ := actualStockAffineChart_sameMoment_pairOrbit ψ₀ μ₀ hInv₀ B R H χ hMark A₀
      z x (hS₀₂ hz) (hM x hx).1 he.symm
    exact ha ▸ hStable₀₂ a z hz
  · intro x hx y hy he
    obtain ⟨a,ha⟩ := actualStockAffineChart_sameMoment_pairOrbit ψ₁ μ₁ hInv₁ B R H χ hMark A₁
      y (t₀₁ x) (hS₁₂ hy) (hM x hx).2.1 he.symm
    exact ha ▸ hStable₁₂ a y hy

#print axioms actualStockGaugeTripleMomentImage_subset
#print axioms actualStockGaugeTripleMomentImage_eq_of_saturation
#print axioms actualStockMarkedTransition_physicalMoment
#print axioms actualStockGaugeTripleMomentImage_eq_fromOriginalCharts
end CannasHarness.Chapter28ActualStockTripleMomentImage
