import CannasHarness.Chapter28ActualSymplecticComparisonGaugeClosed

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Metric Module ContinuousAlternatingMap
open scoped ContDiff Manifold Topology
namespace RawActualOriginalClosedCornerGauge
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualNativeHamiltonianGaugeVariation
open CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
open CannasHarness.Chapter28ActualSymplecticComparisonGaugeClosed

local notation "I" => Fin 4
local notation "J" => Fin 1
local notation "N" => Fin 5
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "X" => (L×(F×W))
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "S₀" => ({0,1,2}:Finset I)
local notation "Y" => ActualMixedMomentCoordinates J S₀
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- Literal three collapsed and one noncollapsed native phases on
an actual original symplectic self-comparison. The computed lift
reconstructs its existing descended gauge, and the native within
exterior derivative vanishes also at the three-wall intersection. -/
theorem actualMixedThreeWallOriginalGauge_closed
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ Vᵃ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (b:PartialDiffeomorph Iₘ Iₘ M M ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (hbμ:∀q∈b.source,μ (b q)=μ q)
    (hbη:∀q∈b.source,Form.pullback (b:M→M) η.form q=η.form q) :
    let δ := actualNativeMarkedTransition A.nativeChart b A.nativeChart
    let m := μ∘A.nativeChart
    let c := μ (A.nativeChart (1,0))
    let Yₘ := actualStockGaugePairMomentImage δ m
    ∀(g:actualStockGaugeOpen δ→P),ActualStockPairGauge δ g→
      ∀(k:Yₘ→P),ActualStockMomentGaugeDescends δ m g k→
      ∀(x:X),x∈δ.source→x.2.2 0=0→x.2.2 1=0→x.2.2 2=0→x.2.2 3≠0→
      let p := actualStockMixedMomentEncode S₀ R c (m x)
      ∃r>0,∃ε>0, let Q := actualJointSquaredBox (ActualCollapsedIndex S₀) (closedBall p.1 r) r
        let U := ball p ε∩Q
        ∃ℓ:Y→Uᵃ, ℓ p=0 ∧ ContDiffOn ℝ ∞ ℓ U ∧
          (∀u∈U,∀(hu:actualStockMixedMomentRead S₀ R c u∈Yₘ)(h₀:m x∈Yₘ),
            k ⟨m x,h₀⟩*actualStockCornerPairPeriodExp (ℓ u)=k ⟨actualStockMixedMomentRead S₀ R c u,hu⟩) ∧
          ∀u∈U,extDerivWithin (actualStockGaugeAngleForm S₀ R ℓ) U u=0 := by
  intro δ m c Yₘ g hg k hk x hx h₀ h₁ h₂ h₃ p
  have hMask (i:I) : i∈S₀↔x.2.2 i=0 := by
    have hMem₀ : (0:I)∈S₀ := by decide
    have hMem₁ : (1:I)∈S₀ := by decide
    have hMem₂ : (2:I)∈S₀ := by decide
    have hMem₃ : (3:I)∉S₀ := by decide
    fin_cases i
    · exact iff_of_true hMem₀ h₀
    · exact iff_of_true hMem₁ h₁
    · exact iff_of_true hMem₂ h₂
    · exact iff_of_false hMem₃ h₃
  obtain ⟨_,r,hr,ε,hε,_,_,ℓ,hC,hL,hRec,_,hExt⟩ :=
    actualOriginalSymplecticSelfComparison_cornerClosedGauge ψ η μ hψ hμ B R hR H χ hMark A b hb hbμ hbη
      g hg k hk S₀ x hx hMask
  exact ⟨r,hr,ε,hε,ℓ,hC,hL,hRec,hExt⟩

/-- Literal same-native Hamiltonian pullback uses the *plus* original
moment evaluation in the second vector and the *minus* first-vector
one, not an unsigned base model or a chosen angular derivative. -/
theorem actualNativePeriodGauge_signedMixedTerms
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (b:M→M) (a:M→Vᵃ) (g:G) (x:M) (A:E→L[ℝ]Vᵃ)
    (ha:HasMFDerivAt Iₘ 𝓘(ℝ,Vᵃ) a x A)
    (hb:b=ᶠ[𝓝 x](fun y↦ψ.action (g*actualStockPeriodExp (a y)) y)) (v w:E) :
    Form.eval₂ (Form.pullback b η.form) x v w=Form.eval₂ η.form x v w+
      (show V from (mfderiv Iₘ 𝓘(ℝ,V) μ x:E→L[ℝ]V) w) (actualStockPeriodExponentialJet (A v))-
      (show V from (mfderiv Iₘ 𝓘(ℝ,V) μ x:E→L[ℝ]V) v) (actualStockPeriodExponentialJet (A w)) :=
  actualNativeHamiltonianGauge_pullbackEval ψ η μ hψ hμ b a g x A ha hb v w

#print axioms actualMixedThreeWallOriginalGauge_closed
#print axioms actualNativePeriodGauge_signedMixedTerms
end RawActualOriginalClosedCornerGauge
