import CannasHarness.Chapter28ActualOriginalCrossMarkGaugeAgreement

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualOriginalCrossMarkGaugeAgreement
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualFullStockPairMarkEquivalence
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
open CannasHarness.Chapter28ActualOriginalCrossMarkGaugeAgreement

/-- The two active/free splittings can have opposite ranks.
The literal integer phase changes preserve the original torus
and have a genuine inverse, even across that change of splitting. -/
theorem raw_actualCrossMarkIntegral_zeroToTwoActive
    (B:Basis (Fin 0⊕Fin 2) ℤ (Fin 2→ℤ)) (C:Basis (Fin 2⊕Fin 0) ℤ (Fin 2→ℤ))
    (p:(Fin 2→Circle)×(Fin 0→Circle)) :
    let p' := actualStockCrossChartPairPhase B C p
    actualStockOverlapPairMark C p'=actualStockOverlapPairMark B p ∧
      actualStockCrossChartPairPhase C B p'=p := by
  exact ⟨actualStockCrossChartPairPhase_ambient B C p,actualStockCrossChartPairPhase_inverse B C p⟩

local notation "I" => Fin 1
local notation "J" => Fin 1
local notation "K" => Fin 2
local notation "L" => Fin 0
local notation "N" => Fin 2
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D₀" => CircleProductModel J
local notation "D₁" => CircleProductModel L
local notation "X₀" => ActualGaugeStockSpace I J
local notation "X₁" => ActualGaugeStockSpace K L
local notation "I₀" => 𝓘(ℝ,D₀×((J→ℝ)×(I→Complex)))
local notation "I₁" => 𝓘(ℝ,D₁×((L→ℝ)×(K→Complex)))
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas₀ : ChartedSpace D₀ (J→Circle) := standardCircleProductChartedSpace J
local instance angleAtlas₁ : ChartedSpace D₁ (L→Circle) := standardCircleProductChartedSpace L
local instance stockAtlas₀ : ChartedSpace (D₀×((J→ℝ)×(I→Complex))) X₀ :=
  prodChartedSpace D₀ (J→Circle) ((J→ℝ)×(I→Complex)) ((J→ℝ)×(I→Complex))
local instance stockAtlas₁ : ChartedSpace (D₁×((L→ℝ)×(K→Complex))) X₁ :=
  prodChartedSpace D₁ (L→Circle) ((L→ℝ)×(K→Complex)) ((L→ℝ)×(K→Complex))

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- One and two active slots are unrelated chart markings at a
genuine common original point. When its indicated slot is zero,
the point lies outside the free dense stratum, yet both actual
translations are still exactly the same original G element. -/
theorem raw_actualOriginalCrossMark_zeroFace_phaseAgreement
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart K L ψ μ)
    (b:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (hbμ:∀q∈b.source,μ (b q)=μ q) :
    let e := A.affine.nativeChart
    let e' := A'.affine.nativeChart
    let U := actualOriginalCrossMarkWindow e e' b
    let P := actualOriginalCrossMarkBothPositive e e' b
    U⊆closure P ∧ (U.Nonempty↔P.Nonempty) ∧
    ∃(g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e b e) (μ∘e))
      (g':ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e' b e') (μ∘e')),
      let k := actualOriginalCrossMarkPairLeft e e' b μ g
      let k' := actualOriginalCrossMarkPairRight e e' b μ g'
      ∀(q:U), (e.symm q.val).2.2 (0:I)=0→q.val∉P ∧
        ∀h:μ q.val∈μ '' U,
          actualStockOverlapPairMark A.lattice (k ⟨μ q.val,h⟩)=
            actualStockOverlapPairMark A'.lattice (k' ⟨μ q.val,h⟩) ∧
          actualStockCrossChartPairPhase A.lattice A'.lattice (k ⟨μ q.val,h⟩)=k' ⟨μ q.val,h⟩ := by
  intro e e' U P
  obtain ⟨g,g',h⟩ := exists_actualOriginalCrossMarkGaugeAgreement ψ η μ hμ A A' b hb hbμ
  obtain ⟨_,_,hD,hN,_,_,hEq,hPair,_⟩ := h
  refine ⟨hD,hN,g,g',?_⟩
  intro k k' q hz
  refine ⟨fun hq↦hq.2.1 (0:I) hz,?_⟩
  intro hv
  exact ⟨hEq ⟨μ q.val,hv⟩,hPair ⟨μ q.val,hv⟩⟩

#print axioms raw_actualCrossMarkIntegral_zeroToTwoActive
#print axioms raw_actualOriginalCrossMark_zeroFace_phaseAgreement
end RawActualOriginalCrossMarkGaugeAgreement
