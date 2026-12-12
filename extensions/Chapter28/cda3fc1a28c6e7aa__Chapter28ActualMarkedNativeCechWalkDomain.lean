import CannasHarness.Chapter28ActualNativeComparisonAtlas
import CannasHarness.Chapter28ActualThreeMarkMomentOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualOriginalWindowMeridianSection
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualNativeComparisonAtlas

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

omit [Fintype N] in
/-- The actual initial point follows the native 01 arrow into the
12 chart, and also lies in both the 01 and the 02 original
comparison windows. Each edge can have its own integral mark. -/
def actualMarkedNativeCechWalkDomain
    (e₀:PartialDiffeomorph I₀ₓ IP X₀ P ∞) (e₁:PartialDiffeomorph I₁ₓ IP X₁ P ∞)
    (e₂:PartialDiffeomorph I₂ₓ IP X₂ P ∞) (b₀ b₁ b₂:T) : Set P :=
  actualOriginalGaugeChartWindow e₀ b₀ ∩
    (actualOriginalGaugeChartWindow e₂ b₂ ∩ b₀ ⁻¹' actualOriginalGaugeChartWindow e₁ b₁)

variable (φ:SmoothAction (CircleProductModel N) (N→Circle) F P) (ν:P→CircleProductModel N→L[ℝ]ℝ)
  (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ φ ν)
  (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ φ ν)
  (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ φ ν)
  (b₀ b₁ b₂:PartialDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) P P ∞)
local notation "e₀" => A₀.affine.nativeChart
local notation "e₁" => A₁.affine.nativeChart
local notation "e₂" => A₂.affine.nativeChart
local notation "U₀" => (actualOriginalGaugeChartWindow e₀ b₀)
local notation "U₁" => (actualOriginalGaugeChartWindow e₁ b₁)
local notation "U₂" => (actualOriginalGaugeChartWindow e₂ b₂)
local notation "U" => (actualMarkedNativeCechWalkDomain e₀ e₁ e₂ b₀ b₁ b₂)
local notation "Y" => (ν '' U)

theorem actualMarkedNativeCechWalkDomain_constraint
    (h₀:∀g:G,∀x∈b₀.source,φ.action g x∈b₀.source ∧ b₀ (φ.action g x)=φ.action g (b₀ x))
    (h₁:∀g:G,∀x∈b₁.source,φ.action g x∈b₁.source ∧ b₁ (φ.action g x)=φ.action g (b₁ x))
    (h₂:∀g:G,∀x∈b₂.source,φ.action g x∈b₂.source ∧ b₂ (φ.action g x)=φ.action g (b₂ x)) :
    let Z := (b₀.source∩b₀ ⁻¹' U₁)∩U₂
    IsOpen U ∧ (∀g:G,∀x∈U,φ.action g x∈U) ∧ U=U₀∩Z ∧ IsOpen Z ∧ (∀g:G,∀x∈Z,φ.action g x∈Z) := by
  intro Z
  have ho₀ := actualOriginalGaugeChartWindow_isOpen e₀ b₀
  have ho₁ := actualOriginalGaugeChartWindow_isOpen e₁ b₁
  have ho₂ := actualOriginalGaugeChartWindow_isOpen e₂ b₂
  have hs₀ := actualOriginalGaugeChartWindow_stable φ ν A₀ b₀ h₀
  have hs₁ := actualOriginalGaugeChartWindow_stable φ ν A₁ b₁ h₁
  have hs₂ := actualOriginalGaugeChartWindow_stable φ ν A₂ b₂ h₂
  have hZ : IsOpen Z := (b₀.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage b₀.open_source ho₁).inter ho₂
  have hEq : U=U₀∩Z := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1,⟨hx.1.2.1,hx.2.2⟩,hx.2.1⟩
    · intro hx
      exact ⟨hx.1,hx.2.2,hx.2.1.2⟩
  have hz (g:G) (x:P) (hx:x∈Z) : φ.action g x∈Z := by
    obtain ⟨hS,hB⟩ := h₀ g x hx.1.1
    refine ⟨⟨hS,?_⟩,hs₂ g x hx.2⟩
    change b₀ (φ.action g x)∈U₁
    rw [hB]
    exact hs₁ g (b₀ x) hx.1.2
  refine ⟨hEq.symm ▸ ho₀.inter hZ,?_,hEq,hZ,hz⟩
  intro g x hx
  rw [hEq] at hx ⊢
  exact ⟨hs₀ g x hx.1,hz g x hx.2⟩

/-- The reached mixed-mark walk has relative open physical image
inside the TRUE first marked edge image. The proof uses the
actual meridian to transport a common witness, not a chart-range
intersection inferred without witnesses. -/
theorem actualMarkedNativeCechWalkDomain_openCut
    (hInv:∀g:G,∀x:P,ν (φ.action g x)=ν x)
    (h₀:∀g:G,∀x∈b₀.source,φ.action g x∈b₀.source ∧ b₀ (φ.action g x)=φ.action g (b₀ x))
    (h₁:∀g:G,∀x∈b₁.source,φ.action g x∈b₁.source ∧ b₁ (φ.action g x)=φ.action g (b₁ x))
    (h₂:∀g:G,∀x∈b₂.source,φ.action g x∈b₂.source ∧ b₂ (φ.action g x)=φ.action g (b₂ x)) :
    ∃O:Set V,IsOpen O ∧ O∩(ν '' U₀)=Y := by
  obtain ⟨_,_,he,ho,hG⟩ := actualMarkedNativeCechWalkDomain_constraint φ ν A₀ A₁ A₂ b₀ b₁ b₂ h₀ h₁ h₂
  rw [he]
  exact actualOriginalGaugeAttainedWindow_openCut φ ν hInv A₀ b₀ h₀ _ ho hG

/-- Three actual physical value projections. The 12 projection
uses the actual middle native point rather than assuming the
initial point is in the 12 chart. -/
theorem actualMarkedNativeCechWalk_attained_projections
    (hM:∀x∈b₀.source,ν (b₀ x)=ν x) :
    Y⊆ν '' U₀ ∧ Y⊆ν '' U₁ ∧ Y⊆ν '' U₂ := by
  refine ⟨image_mono inter_subset_left,?_,?_⟩
  · rintro v ⟨x,hx,he⟩
    exact ⟨b₀ x,hx.2.2,(hM x hx.1.2.1).trans he⟩
  · exact image_mono (fun _ (hx: _∈U₀∩(U₂∩b₀ ⁻¹' U₁))↦hx.2.1)

variable {a:(N→Circle)→M→M} {μ:M→CircleProductModel N→L[ℝ]ℝ} {Ω:Form E M 2} {Λ:Form F P 2}

/-- The marked walk is a restriction of the true native triple
comparison on the actual reached nerve, with the exact original
middle cancellation. -/
theorem actualMarkedNativeCechWalk_in_reached_triple
    (S:ActualNativeComparisonAtlas ι a φ.action μ ν Ω Λ) (i j k:ι) :
    let B₀ := S.transition i j
    let B₁ := S.transition j k
    let B₂ := S.transition i k
    let W := actualMarkedNativeCechWalkDomain e₀ e₁ e₂ B₀ B₁ B₂
    W⊆(B₀.trans B₁).source ∧ ν '' W⊆S.tripleAttained i j k ∧ EqOn B₂ (B₁∘B₀) W := by
  intro B₀ B₁ B₂ W
  have H₀ := S.transition_checked i j
  have H₁ := S.transition_checked j k
  have hW (x:P) (hx:x∈W) : x∈(B₀.trans B₁).source := by
    have h₀ : x∈B₀.source := hx.1.2.1
    have h₁ : B₀ x∈B₁.source := hx.2.2.2.1
    have v₀ : ν x∈S.windows i∩S.windows j := (H₀.source_iff x).mp h₀
    have v₁ : ν (B₀ x)∈S.windows j∩S.windows k := (H₁.source_iff (B₀ x)).mp h₁
    rw [show ν (B₀ x)=ν x from H₀.physical_moment x h₀] at v₁
    exact ((H₀.actualTrans H₁).source_iff x).mpr ⟨v₀,v₁⟩
  have hs : (B₀.trans B₁).source=ν ⁻¹' ((S.windows i∩S.windows j)∩S.windows k) :=
    (actualRepeatedNativeComparison_triple (S.checked i) (S.checked j) (S.checked k)).1
  have hComp : EqOn B₂ (B₁∘B₀) (ν ⁻¹' ((S.windows i∩S.windows j)∩S.windows k)) :=
    (actualRepeatedNativeComparison_triple (S.checked i) (S.checked j) (S.checked k)).2.2.2
  have hSub : W⊆(B₀.trans B₁).source := hW
  refine ⟨hSub,image_mono hSub,?_⟩
  intro x hx
  exact hComp (hs ▸ hW x hx)

#print axioms actualMarkedNativeCechWalkDomain_constraint
#print axioms actualMarkedNativeCechWalkDomain_openCut
#print axioms actualMarkedNativeCechWalk_attained_projections
#print axioms actualMarkedNativeCechWalk_in_reached_triple
end CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain
