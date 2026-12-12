import CannasHarness.Chapter28ActualCrossMarkCommonAttainedMomentOpen

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualCrossMarkCommonMomentOpen
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
open CannasHarness.Chapter28ActualCrossMarkCommonAttainedMomentOpen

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
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas₀ : ChartedSpace D₀ (J→Circle) := standardCircleProductChartedSpace J
local instance angleAtlas₁ : ChartedSpace D₁ (L→Circle) := standardCircleProductChartedSpace L
local instance stockAtlas₀ : ChartedSpace (D₀×((J→ℝ)×(I→Complex))) (ActualGaugeStockSpace I J) :=
  prodChartedSpace D₀ (J→Circle) ((J→ℝ)×(I→Complex)) ((J→ℝ)×(I→Complex))
local instance stockAtlas₁ : ChartedSpace (D₁×((L→ℝ)×(K→Complex))) (ActualGaugeStockSpace K L) :=
  prodChartedSpace D₁ (L→Circle) ((L→ℝ)×(K→Complex)) ((L→ℝ)×(K→Complex))

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Ambient neighborhoods recovering exactly the true common
attained range on each side, even at a nonfree original common
witness. Different active ranks and all original chart conditions
are retained. -/
theorem raw_actualCrossMarkCommonMoment_zeroFace_relativeOpens
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart K L ψ μ)
    (b:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (q:M) (hq:q∈actualOriginalCrossMarkWindow A.affine.nativeChart A'.affine.nativeChart b)
    (hz:(A.affine.nativeChart.symm q).2.2 (0:I)=0) :
    let U := actualOriginalCrossMarkWindow A.affine.nativeChart A'.affine.nativeChart b
    let W₀ := actualOriginalGaugeChartWindow A.affine.nativeChart b
    let W₁ := actualOriginalGaugeChartWindow A'.affine.nativeChart b
    q∉actualOriginalCrossMarkBothPositive A.affine.nativeChart A'.affine.nativeChart b ∧
      ∃O₀ O₁:Set V,IsOpen O₀ ∧ IsOpen O₁ ∧ μ q∈O₀∩O₁ ∧
        O₀∩(μ '' W₀)=μ '' U ∧ O₁∩(μ '' W₁)=μ '' U := by
  intro U W₀ W₁
  have hI := actualOriginalMoment_invariant_of_abelian ψ η μ hμ
  obtain ⟨O₀,O₁,hO₀,hO₁,hE₀,hE₁⟩ := actualOriginalCrossMarkCommonAttainedMoment_ambientOpen ψ μ hI A A' b hb
  have hq₀ : μ q∈O₀∩(μ '' W₀) := hE₀.symm ▸ mem_image_of_mem μ hq
  have hq₁ : μ q∈O₁∩(μ '' W₁) := hE₁.symm ▸ mem_image_of_mem μ hq
  exact ⟨fun hp↦hp.2.1 (0:I) hz,O₀,O₁,hO₀,hO₁,⟨hq₀.1,hq₁.1⟩,hE₀,hE₁⟩

#print axioms raw_actualCrossMarkCommonMoment_zeroFace_relativeOpens
end RawActualCrossMarkCommonMomentOpen
