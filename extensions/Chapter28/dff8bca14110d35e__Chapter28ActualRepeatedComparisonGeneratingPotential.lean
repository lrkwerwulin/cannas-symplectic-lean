import CannasHarness.Chapter28ActualRepeatedSaturatedComparison
import CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
import CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Metric Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualRepeatedComparisonGeneratingPotential
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualGeneratingPotentialAngleRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison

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
local notation "𝒫" => (L×C)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "X" => (L×(Fʸ×W))
local notation "Iₓ" => 𝓘(ℝ,D×(Fʸ×W))
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "Y" => ActualMixedMomentCoordinates J
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(Fʸ×W)) X := prodChartedSpace D L (Fʸ×W) (Fʸ×W)

omit [DecidableEq I] [Fintype N] in
/-- A genuine stock chart point is in the repeated-comparison
source exactly when it is in the source chart, its original
moment is in both actual windows, and its original image lies in
the same chart target. The final chart restriction is not dropped. -/
theorem actualRepeatedComparison_stockSource_iff
    (a:G→M→M) (b:G→P→P) (μ:M→V) (ν:P→V) (Ω:Form E M 2) (Λ:Form F P 2)
    (O₀ O₁:Set V) (e₀ e₁:PartialDiffeomorph I₀ I₁ M P ∞)
    (h₀:ActualNativeSaturatedComparison a b μ ν Ω Λ O₀ e₀)
    (h₁:ActualNativeSaturatedComparison a b μ ν Ω Λ O₁ e₁)
    (A:PartialDiffeomorph Iₓ I₁ X P ∞) (x:X) :
    let B := actualRepeatedNativeComparison e₀ e₁
    let δ := actualNativeMarkedTransition A B A
    x∈δ.source ↔ x∈A.source ∧ ν (A x)∈O₀∩O₁ ∧ B (A x)∈A.target := by
  intro B δ
  rw [actualNativeMarkedTransition_source A B A x]
  have hB := actualRepeatedNativeComparison_saturated h₀ h₁
  rw [hB.source_eq]; rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- Original time-one repeat comparison: construct the already
appropriate native and downstairs gauge (neither supplied), then
obtain its normalized true corner generating scalar and restore the
same original comparison from the actual scalar derivative. -/
theorem exists_actualRepeatedComparison_originalGeneratingPotential
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (φ:SmoothAction Dɢ G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (O₀ O₁:Set V) (e₀ e₁:PartialDiffeomorph I₀ I₁ M P ∞)
    (h₀:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₀ e₀)
    (h₁:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₁ e₁)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ Vᵃ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart Fʸ B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 φ ν) :
    let b := actualRepeatedNativeComparison e₀ e₁
    let δ := actualNativeMarkedTransition A.nativeChart b A.nativeChart
    let m := ν∘A.nativeChart
    let c := ν (A.nativeChart (1,0))
    ∃g:ActualOriginalStockMomentGaugeArrow δ m,
      ∀(S:Finset I)(x:X)(hx:x∈δ.source),(∀i:I,i∈S↔x.2.2 i=0)→
      ∃r>0,∃ε>0,∃ℓ:Y S→Uᵃ,
        ActualStockCornerGeneratingPotentialData S R c δ m g.down (m x) r ε ℓ ∧
        let Eₘ := actualStockMixedMomentEncode S R c
        let p := Eₘ (m x)
        let D₀ := actualGeneratingPotentialSubcorner S p r ε
        let f := actualStockCornerGeneratingPotential S R p ℓ
        ∀y:actualStockGaugeOpen δ,Eₘ (m y.1)∈D₀→b (A.nativeChart y.1)=
          φ.action (actualStockOverlapPairMark B (g.down ⟨m x,mem_image_of_mem m hx⟩)*
            actualStockPeriodExp (actualStockMarkedAngleVector R
              (actualStockGaugePotentialSlope S R (fderivWithin ℝ f D₀ (Eₘ (m y.1)))))) (A.nativeChart y.1) := by
  intro b δ m c
  have hB := actualRepeatedNativeComparison_saturated h₀ h₁
  have hInv := actualOriginalMoment_invariant_of_abelian φ ζ ν hν
  obtain ⟨g⟩ := exists_actualOriginalStockMomentGaugeArrow φ ν hInv φ ν B R H χ hMark A A b
    hB.action_source hB.physical_moment (fun _↦rfl)
  refine ⟨g,?_⟩
  exact actualOriginalSymplecticSelfComparison_cornerGeneratingPotential φ ζ ν hφ hν
    B R hR H χ hMark A b hB.action_source hB.physical_moment hB.physical_form
    g.native g.native_property g.down g.downstairs

#print axioms actualRepeatedComparison_stockSource_iff
#print axioms exists_actualRepeatedComparison_originalGeneratingPotential
end CannasHarness.Chapter28ActualRepeatedComparisonGeneratingPotential
