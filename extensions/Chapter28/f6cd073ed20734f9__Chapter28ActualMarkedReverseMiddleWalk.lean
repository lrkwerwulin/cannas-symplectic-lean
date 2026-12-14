import CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualMarkedReverseMiddleWalk
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualOriginalWindowMeridianSection
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain

variable {ι I₀ J₀ I₁ J₁ I₂ J₂ N E F M P:Type}
  [Fintype I₀] [Fintype J₀] [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "IP" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph IP IP P P ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local notation "D₀" => CircleProductModel J₀
local notation "L₀" => (J₀→Circle)
local notation "F₀" => (J₀→ℝ)
local notation "W₀" => (I₀→Complex)
local notation "X₀" => ActualGaugeStockSpace I₀ J₀
local notation "I₀ₓ" => 𝓘(ℝ,D₀×(F₀×W₀))
local instance angleAtlas₀ : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace J₀
local instance stockAtlas₀ : ChartedSpace (D₀×(F₀×W₀)) X₀ := prodChartedSpace D₀ L₀ (F₀×W₀) (F₀×W₀)
local notation "D₁" => CircleProductModel J₁
local notation "L₁" => (J₁→Circle)
local notation "F₁" => (J₁→ℝ)
local notation "W₁" => (I₁→Complex)
local notation "X₁" => ActualGaugeStockSpace I₁ J₁
local notation "I₁ₓ" => 𝓘(ℝ,D₁×(F₁×W₁))
local instance angleAtlas₁ : ChartedSpace D₁ L₁ := standardCircleProductChartedSpace J₁
local instance stockAtlas₁ : ChartedSpace (D₁×(F₁×W₁)) X₁ := prodChartedSpace D₁ L₁ (F₁×W₁) (F₁×W₁)
local notation "D₂" => CircleProductModel J₂
local notation "L₂" => (J₂→Circle)
local notation "F₂" => (J₂→ℝ)
local notation "W₂" => (I₂→Complex)
local notation "X₂" => ActualGaugeStockSpace I₂ J₂
local notation "I₂ₓ" => 𝓘(ℝ,D₂×(F₂×W₂))
local instance angleAtlas₂ : ChartedSpace D₂ L₂ := standardCircleProductChartedSpace J₂
local instance stockAtlas₂ : ChartedSpace (D₂×(F₂×W₂)) X₂ := prodChartedSpace D₂ L₂ (F₂×W₂) (F₂×W₂)

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

variable (φ:SmoothAction (CircleProductModel N) (N→Circle) F P) (ζ:SymplecticForm F P) (ν:P→CircleProductModel N→L[ℝ]ℝ)
  (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ φ ν)
  (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ φ ν)
  (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ φ ν)
  {a:(N→Circle)→M→M} {μ:M→CircleProductModel N→L[ℝ]ℝ} {Ω:Form E M 2}
  (S:ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form) (i j k:ι)
local notation "e₀" => A₀.affine.nativeChart
local notation "e₁" => A₁.affine.nativeChart
local notation "e₂" => A₂.affine.nativeChart
local notation "B₀" => (S.transition i j)
local notation "B₁" => (S.transition j k)
local notation "B₂" => (S.transition i k)
local notation "U₀" => (actualOriginalGaugeChartWindow e₀ B₀)
local notation "U₁" => (actualOriginalGaugeChartWindow e₁ B₁)
local notation "U₂" => (actualOriginalGaugeChartWindow e₂ B₂)
local notation "U" => (actualMarkedNativeCechWalkDomain e₀ e₁ e₂ B₀ B₁ B₂)
local notation "Y" => (ν '' U)
local notation "G₀" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₀ B₀ e₀) (ν∘e₀))
local notation "G₁" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁))
local notation "G₂" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₂ B₂ e₂) (ν∘e₂))


/-- The true same-point 01→12 walk can be read as 02→21.
The transported middle point is the actual original inverse
image, so the same middle marked chart suffices in reverse. -/
theorem actualMarkedReverseMiddleWalk (x:P) (hx:x∈U) :
    x ∈ actualMarkedNativeCechWalkDomain e₂ e₁ e₀ B₂ (S.transition k j) B₀ := by
  have hx₀ : x ∈ (B₀).source := hx.1.2.1
  have hx₂ : x ∈ (B₂).source := hx.2.1.2.1
  have hP₀ := ((S.transition_checked i j).source_iff x).mp hx₀
  have hP₂ := ((S.transition_checked i k).source_iff x).mp hx₂
  have hxi : x ∈ (S.arrows i).target := ((S.checked i).target_iff x).mpr hP₀.1
  let y := (S.arrows i).symm x
  have hyi := (S.arrows i).map_target hxi
  have hν := (S.checked i).inverse_moment x hxi
  have hyj : y ∈ (S.arrows j).source := ((S.checked j).source_iff y).mpr (hν.symm ▸ hP₀.2)
  have hyk : y ∈ (S.arrows k).source := ((S.checked k).source_iff y).mpr (hν.symm ▸ hP₂.2)
  have ht : (S.arrows i) y = x := (S.arrows i).right_inv hxi
  have e₁v : B₀ x = S.arrows j y :=
    (congrArg (B₀ : P → P) ht.symm).trans (S.transition_at_shared_source i j y hyi hyj).2
  have e₂v : B₂ x = S.arrows k y :=
    (congrArg (B₂ : P → P) ht.symm).trans (S.transition_at_shared_source i k y hyi hyk).2
  have hrev := S.transition_at_shared_source k j y hyk hyj
  have hrevS : B₂ x ∈ (S.transition k j).source := e₂v.symm ▸ hrev.1
  have hrevE : S.transition k j (B₂ x) = B₀ x :=
    (congrArg (S.transition k j : P → P) e₂v).trans (hrev.2.trans e₁v.symm)
  have hr₁ : B₂ x ∈ (e₁).target := by
    have h := hx.2.2.2.2
    have he : B₁ (B₀ x) = B₂ x :=
      ((congrArg (B₁ : P → P) e₁v).trans (S.transition_at_shared_source j k y hyj hyk).2).trans e₂v.symm
    exact he ▸ h
  have hrr : S.transition k j (B₂ x) ∈ (e₁).target := hrevE.symm ▸ hx.2.2.1
  exact ⟨hx.2.1,hx.1,hr₁,hrevS,hrr⟩

#print axioms actualMarkedReverseMiddleWalk
end CannasHarness.Chapter28ActualMarkedReverseMiddleWalk
