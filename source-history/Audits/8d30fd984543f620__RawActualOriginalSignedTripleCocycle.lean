import CannasHarness.Chapter28ActualOriginalSignedTriplePhase
import CannasHarness.Chapter28ActualThreeBoxSquaredPhaseCocycle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalSignedTripleCocycle
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualNativeMarkedTripleTransition
open CannasHarness.Chapter28ActualStockAxisPhaseCocycle
open CannasHarness.Chapter28ActualStockGlobalAxisPhase
open CannasHarness.Chapter28ActualOriginalSignedTriplePhase
open CannasHarness.Chapter28ActualTwoSquaredRadiusPhase
open CannasHarness.Chapter28ActualStockTwoAxisParameters
open CannasHarness.Chapter28ActualThreeBoxSquaredPhaseCocycle

local notation "Iℂ" => 𝓘(ℝ,Complex)
local notation "Bℂ" => PartialDiffeomorph Iℂ Iℂ Complex Complex ∞

def actualComplexNegativeWindow : Bℂ :=
  let e : Complex ≃ₘ^∞⟮Iℂ,Iℂ⟯ Complex :=
    { toEquiv := ⟨fun z↦-z,fun z↦-z,neg_neg,neg_neg⟩
      contMDiff_toFun := (contDiff_id.neg:ContDiff ℝ ∞ (fun z:Complex↦-z)).contMDiff
      contMDiff_invFun := (contDiff_id.neg:ContDiff ℝ ∞ (fun z:Complex↦-z)).contMDiff }
  e.toPartialDiffeomorph

/-- Three honest windows can be defined at the same points without
the comparisons composing: the independent direct map is negation. -/
theorem independentlyChosenNativeWindows_doNotCompose :
    let e : Bℂ := actualNativeIdentityComparison
    let t := actualNativeMarkedTransition e e e
    let v := actualNativeMarkedTransition e actualComplexNegativeWindow e
    ¬ EqOn v (t∘t) (actualSuccessiveNativeOverlap t t ∩ v.source) := by
  intro e t v h
  have hx : (1:Complex)∈actualSuccessiveNativeOverlap t t ∩ v.source :=
    ⟨⟨⟨mem_univ _,mem_univ _,mem_univ _⟩,⟨mem_univ _,mem_univ _,mem_univ _⟩⟩,
      ⟨mem_univ _,mem_univ _,mem_univ _⟩⟩
  have he := h hx
  change -(1:Complex)=1 at he
  norm_num at he

local notation "I" => Fin 2
local notation "J" => Fin 1
local notation "N" => Fin 3
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "D" => CircleProductModel J
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "C" => (I→Circle)
local notation "X" => (L×(F×W))
local notation "V★" => (Dɢ→L[ℝ]ℝ)
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "TX" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

section Original
variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- An actual zero of the chosen active coordinate in the genuine
three-chart overlap. The phase identity is meaningful there, with
all three values of unit norm, and the corresponding coordinate
of the middle and final chart is still zero. -/
theorem actualSameOriginalCollapsedTriple_pointwise
    (ψ:SmoothAction Dɢ G E M) (μ:M→V★) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A₀ A₁ A₂:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (hC₀₁:let ξ := actualStockPeriodExponentialJet (R (Sum.inl (0:I)))
      μ (A₀.nativeChart (1,0)) ξ=μ (A₁.nativeChart (1,0)) ξ)
    (hC₁₂:let ξ := actualStockPeriodExponentialJet (R (Sum.inl (0:I)))
      μ (A₁.nativeChart (1,0)) ξ=μ (A₂.nativeChart (1,0)) ξ)
    (x:X) (hx₀:x∈A₀.nativeChart.source) (hx₁:A₀.nativeChart x∈A₁.nativeChart.target)
    (hx₂:A₀.nativeChart x∈A₂.nativeChart.target) (hZero:x.2.2 0=0) :
    let b : PartialDiffeomorph Iₘ Iₘ M M ∞ := actualNativeIdentityComparison
    let t₀₁ := actualNativeMarkedTransition A₀.nativeChart b A₁.nativeChart
    let t₁₂ := actualNativeMarkedTransition A₁.nativeChart b A₂.nativeChart
    let t₀₂ := actualNativeMarkedTransition A₀.nativeChart b A₂.nativeChart
    ∃ a c d:X→Complex,
      ActualStockAxisPhaseOn t₀₁ 0 t₀₁.source a ∧
      ActualStockAxisPhaseOn t₁₂ 0 t₁₂.source c ∧
      ActualStockAxisPhaseOn t₀₂ 0 t₀₂.source d ∧
      (t₀₁ x).2.2 0=0 ∧ (t₀₂ x).2.2 0=0 ∧
      ‖a x‖=1 ∧ ‖c (t₀₁ x)‖=1 ∧ ‖d x‖=1 ∧ d x=c (t₀₁ x)*a x := by
  intro b t₀₁ t₁₂ t₀₂
  let U : Set X := A₀.nativeChart.source ∩ A₀.nativeChart ⁻¹' (A₁.nativeChart.target∩A₂.nativeChart.target)
  have hF : ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ 0 U :=
    exists_actualSameOriginalSignedTriplePhase ψ μ B R H χ hMark A₀ A₁ A₂ 0 hC₀₁ hC₁₂
  have hx : x∈U := ⟨hx₀,hx₁,hx₂⟩
  obtain ⟨_,h₀₁,h₁₂,h₀₂,_,a,c,d,ha,hc,hd,hE⟩ := hF
  obtain ⟨hu,he⟩ := ha.2 x (h₀₁ hx)
  obtain ⟨hv,he'⟩ := hd.2 x (h₀₂ hx)
  refine ⟨a,c,d,ha,hc,hd,?_,?_,hu,(hc.2 (t₀₁ x) (h₁₂ hx)).1,hv,hE hx⟩
  · rw [he,hZero,zero_mul]
  · rw [he',hZero,zero_mul]
end Original

private theorem rawOneNotZero : (1:I)≠0 := by decide

local notation "P" => StockTwoAxisParameters J (0:I) (1:I) rawOneNotZero

/-- On a genuine triple overlap, the old joint squared pair
satisfies both multiplicative identities, with the distinct middle
angular window read at the actual intermediate point. -/
theorem trueTwoSelectedBoxPhases_atThreeDifferentReads
    (t₀₁ t₁₂ t₀₂:TX) (U:Set X)
    (hi:ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ (0:I) U)
    (hj:ActualStockAxisTripleCocycleOn t₀₁ t₁₂ t₀₂ (1:I) U)
    (l₀₁ l₁₂ l₀₂:L) (C₀₁ C₁₂ C₀₂:Set P) (r₀₁ r₁₂ r₀₂:ℝ)
    (W₀₁:ActualStockTwoSquaredPhaseWindow t₀₁ 0 1 rawOneNotZero l₀₁ C₀₁ r₀₁)
    (W₁₂:ActualStockTwoSquaredPhaseWindow t₁₂ 0 1 rawOneNotZero l₁₂ C₁₂ r₁₂)
    (W₀₂:ActualStockTwoSquaredPhaseWindow t₀₂ 0 1 rawOneNotZero l₀₂ C₀₂ r₀₂)
    (x:X) (hx:x∈U)
    (h₀₁:x∈actualStockAxisReadingOpen l₀₁) (h₁₂:t₀₁ x∈actualStockAxisReadingOpen l₁₂)
    (h₀₂:x∈actualStockAxisReadingOpen l₀₂)
    (he₀₁:actualStockTwoAxisPhysicalRead (0:I) 1 rawOneNotZero l₀₁ x∈twoComplexRadiusBox C₀₁ r₀₁ r₀₁)
    (he₁₂:actualStockTwoAxisPhysicalRead (0:I) 1 rawOneNotZero l₁₂ (t₀₁ x)∈twoComplexRadiusBox C₁₂ r₁₂ r₁₂)
    (he₀₂:actualStockTwoAxisPhysicalRead (0:I) 1 rawOneNotZero l₀₂ x∈twoComplexRadiusBox C₀₂ r₀₂ r₀₂) :
    let p := actualStockTwoSquaredPhasesAt t₀₁ 0 1 rawOneNotZero l₀₁ C₀₁ r₀₁ x
    let q := actualStockTwoSquaredPhasesAt t₁₂ 0 1 rawOneNotZero l₁₂ C₁₂ r₁₂ (t₀₁ x)
    actualStockTwoSquaredPhasesAt t₀₂ 0 1 rawOneNotZero l₀₂ C₀₂ r₀₂ x=(q.1*p.1,q.2*p.2) :=
  actualStockTwoSquaredPhases_cocycle_onThreeWindows t₀₁ t₁₂ t₀₂ 0 1 rawOneNotZero
    hi hj l₀₁ l₁₂ l₀₂ C₀₁ C₁₂ C₀₂ r₀₁ r₁₂ r₀₂ W₀₁ W₁₂ W₀₂ x hx h₀₁ h₁₂ h₀₂ he₀₁ he₁₂ he₀₂

#print axioms independentlyChosenNativeWindows_doNotCompose
#print axioms actualSameOriginalCollapsedTriple_pointwise
#print axioms trueTwoSelectedBoxPhases_atThreeDifferentReads
end RawActualOriginalSignedTripleCocycle
