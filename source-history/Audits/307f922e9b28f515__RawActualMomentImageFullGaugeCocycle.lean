import CannasHarness.Chapter28ActualMomentGaugeTriangleDomains

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualMomentImageFullGaugeCocycle
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualNativeMarkedTripleTransition
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockFullGaugeTriple
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualMomentGaugeTriangleDomains

local notation "I" => Fin 2
local notation "J" => Fin 1
local notation "N" => Fin 3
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

section Same
variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- Two active axes actually vanish on the same Hamiltonian
triple overlap. The resulting point in the original physical
moment image still satisfies the full marked original stock
torus law, not merely two scalar laws at positive radii. -/
theorem realTwoCollapsedAxes_sameOriginalPhysicalGaugeCocycle
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A₀ A₁ A₂:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (hCenter₀₁:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A₀.nativeChart (1,0)) ξ=μ (A₁.nativeChart (1,0)) ξ)
    (hCenter₁₂:∀i:I,let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A₁.nativeChart (1,0)) ξ=μ (A₂.nativeChart (1,0)) ξ)
    (x:X) (hx₀:x∈A₀.nativeChart.source) (hx₁:A₀.nativeChart x∈A₁.nativeChart.target)
    (hx₂:A₀.nativeChart x∈A₂.nativeChart.target) (hZero:x.2.2=0) :
    let b:PartialDiffeomorph Iₘ Iₘ M M ∞ := actualNativeIdentityComparison
    let t₀₁ := actualNativeMarkedTransition A₀.nativeChart b A₁.nativeChart
    let t₁₂ := actualNativeMarkedTransition A₁.nativeChart b A₂.nativeChart
    let t₀₂ := actualNativeMarkedTransition A₀.nativeChart b A₂.nativeChart
    let m₀ := μ∘A₀.nativeChart
    let m₁ := μ∘A₁.nativeChart
    ∃d:ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ m₀ m₁,
      ∃q:actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁,
      q.1=m₀ x ∧ (t₀₁ x).2.2=0 ∧ (t₀₂ x).2.2=0 ∧
        actualStockOverlapPairMark B (d.direct.down (actualStockMomentOverlap02 t₀₁ t₁₂ t₀₂ m₀ m₁ q))=
        actualStockOverlapPairMark B (d.middle.down (actualStockMomentOverlap12 t₀₁ t₁₂ t₀₂ m₀ m₁ q))*
        actualStockOverlapPairMark B (d.first.down (actualStockMomentOverlap01 t₀₁ t₁₂ t₀₂ m₀ m₁ q)) := by
  intro b t₀₁ t₁₂ t₀₂ m₀ m₁
  obtain ⟨hD,⟨d⟩⟩ := exists_actualSameHamiltonianStockMomentGaugeTriangle ψ η μ hμ B R H χ hMark
    A₀ A₁ A₂ hCenter₀₁ hCenter₁₂
  let U := actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂
  have hp : x∈(U:Set X) := hD.symm ▸ (show x∈A₀.nativeChart.source ∩
    A₀.nativeChart ⁻¹' (A₁.nativeChart.target∩A₂.nativeChart.target) from ⟨hx₀,hx₁,hx₂⟩)
  let p : U := ⟨x,hp⟩
  have hq : m₀ x∈actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁ :=
    d.cocycle.domain ▸ mem_image_of_mem m₀ hp
  let q : actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁ := ⟨m₀ x,hq⟩
  refine ⟨d,q,rfl,?_,?_,(d.cocycle.marked B).2.2.2 q⟩
  · funext i
    have h := d.first.native_property.slice (actualStockGaugeTriple01 t₀₁ t₁₂ t₀₂ p) i
    change _*x.2.2 i=(t₀₁ x).2.2 i at h
    rw [hZero] at h
    exact h.symm.trans (mul_zero _)
  · funext i
    have h := d.direct.native_property.slice (actualStockGaugeTriple02 t₀₁ t₁₂ t₀₂ p) i
    change _*x.2.2 i=(t₀₂ x).2.2 i at h
    rw [hZero] at h
    exact h.symm.trans (mul_zero _)
end Same

section Composed
variable {E₀ E₁ E₂ M₀ M₁ M₂:Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
local notation "J₀" => 𝓘(ℝ,E₀)
local notation "J₁" => 𝓘(ℝ,E₁)
local notation "J₂" => 𝓘(ℝ,E₂)

/-- Three potentially different original systems. A physical
covector attained on the three pair windows is actually lifted to
one point with all five original conditions, not three unrelated
choice points in their fibres. Here the direct map is the actual
composition. -/
theorem composedOriginalTriangle_commonPhysicalValue_hasOneTrueWitness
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
    let m₀ := μ₀∘A₀.nativeChart
    let m₁ := μ₁∘A₁.nativeChart
    ∀q∈actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁,
      ∃x:X,m₀ x=q ∧ x∈A₀.nativeChart.source ∧ A₀.nativeChart x∈b₀₁.source ∧
        b₀₁ (A₀.nativeChart x)∈A₁.nativeChart.target ∧ b₀₁ (A₀.nativeChart x)∈b₁₂.source ∧
        b₁₂ (b₀₁ (A₀.nativeChart x))∈A₂.nativeChart.target := by
  intro t₀₁ t₁₂ t₀₂ m₀ m₁ q hq
  obtain ⟨hS,⟨d⟩⟩ := exists_actualOriginalStockMomentGaugeTriangle_composed ψ₀ μ₀ ψ₁ μ₁ ψ₂ μ₂
    hInv₀ hInv₁ B R H χ hMark A₀ A₁ A₂ b₀₁ b₁₂ hb₀₁ hb₁₂ hμ₀₁ hμ₁₂ hCenter₀₁ hCenter₁₂
  have hQ : q∈actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ m₀ := d.cocycle.domain.symm ▸ hq
  obtain ⟨x,hx,hMx⟩ := hQ
  have hx' : x∈actualSuccessiveNativeOverlap t₀₁ t₁₂ := hS ▸ hx
  exact ⟨x,hMx,(actualMarkedSuccessiveOverlap_iff A₀.nativeChart A₁.nativeChart A₂.nativeChart b₀₁ b₁₂ x).mp hx'⟩
end Composed

#print axioms realTwoCollapsedAxes_sameOriginalPhysicalGaugeCocycle
#print axioms composedOriginalTriangle_commonPhysicalValue_hasOneTrueWitness
end RawActualMomentImageFullGaugeCocycle
