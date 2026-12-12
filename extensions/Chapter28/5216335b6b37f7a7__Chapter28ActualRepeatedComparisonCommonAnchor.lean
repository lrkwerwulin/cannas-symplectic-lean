import CannasHarness.Chapter28ActualRepeatedComparisonGaugeTriangle
import CannasHarness.Chapter28ActualMarkedGeneratingPotentialTriangle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualRepeatedComparisonCommonAnchor
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockFullGaugeTriple
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualRepeatedComparisonGaugeTriangle
open CannasHarness.Chapter28ActualMarkedGeneratingPotentialTriangle

variable {I J N E F M P:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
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
local notation "X" => (L×(Fʸ×W))
local notation "Iₓ" => 𝓘(ℝ,D×(Fʸ×W))
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞
local notation "Tₓ" => PartialDiffeomorph Iₓ Iₓ X X ∞
local notation "Y" => ActualMixedMomentCoordinates J
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Dₛ" => actualGeneratingPotentialSubcorner
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(Fʸ×W)) X := prodChartedSpace D L (Fʸ×W) (Fʸ×W)

/-- The three potentials remain those of the very same three
native/downstairs gauge arrows. Their individual actual phase
recoveries are retained, together with one common smaller closed
corner on which the real angles, potentials, and derivatives add. -/
def ActualStockTriangleCommonAnchorOriginalPotentials
    (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c ν:V)
    (t₀₁ t₁₂ t₀₂:Tₓ) (m:X→V) (g:ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ m m) : Prop :=
  let p := actualStockMixedMomentEncode S R c ν
  ∃r₀₁>0,∃ε₀₁>0,∃r₁₂>0,∃ε₁₂>0,∃r₀₂>0,∃ε₀₂>0,∃a b w:Y S→Uᵃ,
    ActualStockCornerGeneratingPotentialData S R c t₀₁ m g.first.down ν r₀₁ ε₀₁ a ∧
    ActualStockCornerGeneratingPotentialData S R c t₁₂ m g.middle.down ν r₁₂ ε₁₂ b ∧
    ActualStockCornerGeneratingPotentialData S R c t₀₂ m g.direct.down ν r₀₂ ε₀₂ w ∧
    ∃r>0,∃ε>0,
      let K := Dₛ S p r ε
      K⊆Dₛ S p r₀₁ ε₀₁ ∧ K⊆Dₛ S p r₁₂ ε₁₂ ∧ K⊆Dₛ S p r₀₂ ε₀₂ ∧
      ActualStockCommonAnchorPotentialTriangleData S R c ν
        (actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m m) r ε a b w

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- Construct all three common-anchor potentials starting from
the actual repeated original time-one comparisons, not supplied
chart self-maps or an assumed triangle. The intermediate point
has the same original physical moment and the same collapsed slots.
The common attained image has literal witnesses in the original
triple chart domain and no comparison extension is asserted. -/
theorem exists_actualRepeatedComparison_commonAnchorOriginalPotentials
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (φ:SmoothAction Dɢ G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (O₀ O₁ O₂:Set V) (e₀ e₁ e₂:T)
    (h₀:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₀ e₀)
    (h₁:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₁ e₁)
    (h₂:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₂ e₂)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart Fʸ B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 φ ν) :
    let t₀₁ := actualNativeMarkedTransition A.nativeChart (actualRepeatedNativeComparison e₀ e₁) A.nativeChart
    let t₁₂ := actualNativeMarkedTransition A.nativeChart (actualRepeatedNativeComparison e₁ e₂) A.nativeChart
    let t₀₂ := actualNativeMarkedTransition A.nativeChart (actualRepeatedNativeComparison e₀ e₂) A.nativeChart
    let m := ν∘A.nativeChart
    let c := m (1,0)
    actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m m=
      ν '' actualRepeatedComparisonTripleChartDomain ν O₀ O₁ O₂ e₀ e₁ e₂ A.nativeChart ∧
    ∃g:ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ m m,
      ∀(S:Finset I)(x:X),x∈(actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂:Set X)→
        (∀i:I,i∈S↔x.2.2 i=0)→ActualStockTriangleCommonAnchorOriginalPotentials S R c (m x) t₀₁ t₁₂ t₀₂ m g := by
  intro t₀₁ t₁₂ t₀₂ m c
  obtain ⟨hU,⟨g⟩⟩ := exists_actualRepeatedComparison_markedGaugeTriangle ψ η μ φ ζ ν hν
    O₀ O₁ O₂ e₀ e₁ e₂ h₀ h₁ h₂ B R H χ hMark A
  refine ⟨hU,g,?_⟩
  intro S x hx hMask
  have hM : m (t₀₁ x)=m x := g.cocycle.sameMoment x hx.1.1
  have hMask' (i:I) : i∈S↔(t₀₁ x).2.2 i=0 := by
    have he := g.first.native_property.slice ⟨x,hx.1.1⟩ i
    change ((g.first.native ⟨x,hx.1.1⟩).2 i:Complex)*x.2.2 i=(t₀₁ x).2.2 i at he
    rw [←he,mul_eq_zero,or_iff_right (Circle.coe_ne_zero _)]
    exact hMask i
  have hB₀₁ := actualRepeatedNativeComparison_saturated h₀ h₁
  have hB₁₂ := actualRepeatedNativeComparison_saturated h₁ h₂
  have hB₀₂ := actualRepeatedNativeComparison_saturated h₀ h₂
  obtain ⟨r₀₁,hr₀₁,ε₀₁,he₀₁,a,ha,_⟩ :=
    actualOriginalSymplecticSelfComparison_cornerGeneratingPotential φ ζ ν hφ hν
      B R hR H χ hMark A (actualRepeatedNativeComparison e₀ e₁)
      hB₀₁.action_source hB₀₁.physical_moment hB₀₁.physical_form
      g.first.native g.first.native_property g.first.down g.first.downstairs S x hx.1.1 hMask
  obtain ⟨r₁₂,hr₁₂,ε₁₂,he₁₂,b,hb,_⟩ :=
    actualOriginalSymplecticSelfComparison_cornerGeneratingPotential φ ζ ν hφ hν
      B R hR H χ hMark A (actualRepeatedNativeComparison e₁ e₂)
      hB₁₂.action_source hB₁₂.physical_moment hB₁₂.physical_form
      g.middle.native g.middle.native_property g.middle.down g.middle.downstairs S (t₀₁ x) hx.1.2 hMask'
  obtain ⟨r₀₂,hr₀₂,ε₀₂,he₀₂,w,hw,_⟩ :=
    actualOriginalSymplecticSelfComparison_cornerGeneratingPotential φ ζ ν hφ hν
      B R hR H χ hMark A (actualRepeatedNativeComparison e₀ e₂)
      hB₀₂.action_source hB₀₂.physical_moment hB₀₂.physical_form
      g.direct.native g.direct.native_property g.direct.down g.direct.downstairs S x hx.2 hMask
  change ActualStockCornerGeneratingPotentialData S R c t₁₂ m g.middle.down (m (t₀₁ x)) r₁₂ ε₁₂ b at hb
  rw [hM] at hb
  refine ⟨r₀₁,hr₀₁,ε₀₁,he₀₁,r₁₂,hr₁₂,ε₁₂,he₁₂,r₀₂,hr₀₂,ε₀₂,he₀₂,a,b,w,ha,hb,hw,?_⟩
  exact actualStockMomentGaugeTriangle_commonAnchorAdditivity t₀₁ t₁₂ t₀₂ m g S R c (m x)
    r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂ hr₀₁ he₀₁ hr₁₂ he₁₂ hr₀₂ he₀₂ a b w ha hb hw

#print axioms exists_actualRepeatedComparison_commonAnchorOriginalPotentials
end CannasHarness.Chapter28ActualRepeatedComparisonCommonAnchor
