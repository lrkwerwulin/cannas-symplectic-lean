import CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualCrossMarkedNativeCechPhases
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualOriginalWindowMeridianSection
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle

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

/-- Restrict the ACTUAL physical marked gauge of an edge to any
physically attained subdomain with a certified projection. -/
def actualMarkedNativeCechEdgePhase
    (ν:P→V) (e:PartialDiffeomorph I₀ₓ IP X₀ P ∞) (t:T)
    (B:Basis (I₀⊕J₀) ℤ (N→ℤ))
    (g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e t e) (ν∘e))
    (Y:Set V) (h:Y⊆ν '' actualOriginalGaugeChartWindow e t) : Y→G :=
  fun v↦actualOriginalGaugeChartWindowPhase e t ν B g ⟨v.val,h v.property⟩

theorem actualMarkedNativeCechEdgePhase_continuous
    (ν:P→V) (e:PartialDiffeomorph I₀ₓ IP X₀ P ∞) (t:T)
    (B:Basis (I₀⊕J₀) ℤ (N→ℤ))
    (g:ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e t e) (ν∘e))
    (Y:Set V) (h:Y⊆ν '' actualOriginalGaugeChartWindow e t) :
    Continuous (actualMarkedNativeCechEdgePhase ν e t B g Y h) :=
  (actualOriginalGaugeChartWindowPhase_continuous e t ν B g).comp (continuous_subtype_val.subtype_mk _)

/-- Native Čech transition data for three independently marked
edges on the true common original walks. In the middle edge the
action is on the literal image of the first edge. -/
structure ActualMarkedNativeCechPhaseData (a:G→P→P) (ν:P→V) (U:Set P) (b₀ b₁ b₂:T)
    (K₀ K₁ K₂:(ν '' U)→G) : Prop where
  continuous₀ : Continuous K₀
  continuous₁ : Continuous K₁
  continuous₂ : Continuous K₂
  cocycle : ∀v:ν '' U,K₂ v=K₁ v*K₀ v
  first_action : ∀x:U,b₀ x.val=a (K₀ ⟨ν x.val,mem_image_of_mem ν x.property⟩) x.val
  middle_action : ∀x:U,b₁ (b₀ x.val)=a (K₁ ⟨ν x.val,mem_image_of_mem ν x.property⟩) (b₀ x.val)
  direct_action : ∀x:U,b₂ x.val=a (K₂ ⟨ν x.val,mem_image_of_mem ν x.property⟩) x.val

variable (φ:SmoothAction (CircleProductModel N) (N→Circle) F P) (ν:P→CircleProductModel N→L[ℝ]ℝ)
  (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ φ ν)
  (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ φ ν)
  (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ φ ν)
  {a:(N→Circle)→M→M} {μ:M→CircleProductModel N→L[ℝ]ℝ} {Ω:Form E M 2} {Λ:Form F P 2}
  (S:ActualNativeComparisonAtlas ι a φ.action μ ν Ω Λ) (i j k:ι)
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

variable [DecidableEq I₀]

/-- For three DIFFERENT local original comparisons in the reached
atlas, independently marked transition phases satisfy the genuine
multiplicative Čech equation on the actual attained walk domain.
Native inverse cancellation and free-density are proved from the
actual maps; continuity carries the equation across the zero faces. -/
theorem actualCrossMarkedNativeCechPhase
    (hνc:Continuous ν) (hInv:∀g:G,∀x:P,ν (φ.action g x)=ν x)
    (g₀:G₀) (g₁:G₁) (g₂:G₂) :
    let p := actualMarkedNativeCechWalk_attained_projections φ ν A₀ A₁ A₂ B₀ B₁ B₂
      (S.transition_checked i j).physical_moment
    let K₀ := actualMarkedNativeCechEdgePhase ν e₀ B₀ A₀.lattice g₀ Y p.1
    let K₁ := actualMarkedNativeCechEdgePhase ν e₁ B₁ A₁.lattice g₁ Y p.2.1
    let K₂ := actualMarkedNativeCechEdgePhase ν e₂ B₂ A₂.lattice g₂ Y p.2.2
    ActualMarkedNativeCechPhaseData φ.action ν U B₀ B₁ B₂ K₀ K₁ K₂ := by
  intro p K₀ K₁ K₂
  have hB₀ := S.transition_checked i j
  have hB₁ := S.transition_checked j k
  have hB₂ := S.transition_checked i k
  have hComp := (actualMarkedNativeCechWalk_in_reached_triple φ ν A₀ A₁ A₂ S i j k).2.2
  have hO := (actualMarkedNativeCechWalkDomain_constraint φ ν A₀ A₁ A₂ B₀ B₁ B₂
    hB₀.action_source hB₁.action_source hB₂.action_source).1
  let r : U→Y := fun x↦⟨ν x.val,mem_image_of_mem ν x.property⟩
  have hR : Continuous r := (hνc.comp continuous_subtype_val).subtype_mk _
  have hK₀ : Continuous K₀ := actualMarkedNativeCechEdgePhase_continuous ν e₀ B₀ A₀.lattice g₀ Y p.1
  have hK₁ : Continuous K₁ := actualMarkedNativeCechEdgePhase_continuous ν e₁ B₁ A₁.lattice g₁ Y p.2.1
  have hK₂ : Continuous K₂ := actualMarkedNativeCechEdgePhase_continuous ν e₂ B₂ A₂.lattice g₂ Y p.2.2
  have hAct₀ (x:U) : B₀ x.val=φ.action (K₀ (r x)) x.val :=
    actualOriginalGaugeChartWindowPhase_action φ ν hInv A₀ B₀ hB₀.physical_moment g₀ _ x.property.1 (p.1 (r x).property)
  have hAct₂ (x:U) : B₂ x.val=φ.action (K₂ (r x)) x.val :=
    actualOriginalGaugeChartWindowPhase_action φ ν hInv A₂ B₂ hB₂.physical_moment g₂ _ x.property.2.1 (p.2.2 (r x).property)
  have hAct₁ (x:U) : B₁ (B₀ x.val)=φ.action (K₁ (r x)) (B₀ x.val) := by
    have hx : B₀ x.val∈U₁ := x.property.2.2
    let u : ν '' U₁ := ⟨ν (B₀ x.val),mem_image_of_mem ν hx⟩
    let v : ν '' U₁ := ⟨ν x.val,p.2.1 (r x).property⟩
    have hv : u=v := Subtype.ext (hB₀.physical_moment _ x.property.1.2.1)
    have he := actualOriginalGaugeChartWindowPhase_action φ ν hInv A₁ B₁ hB₁.physical_moment g₁ _ hx u.property
    change B₁ (B₀ x.val)=φ.action (actualOriginalGaugeChartWindowPhase e₁ B₁ ν A₁.lattice g₁ u) (B₀ x.val) at he
    rw [hv] at he
    exact he
  let Pos := U∩(e₀).symm ⁻¹' ActualStockPositiveAxes I₀ J₀
  let s : Set U := {x | x.val∈Pos}
  have hD : U⊆closure Pos := (actualOriginalGaugePositive_subset_closure e₀ U hO (fun _ hx↦hx.1.1)).2
  have hI : Topology.IsInducing (Subtype.val:U→P) := ⟨rfl⟩
  have him : (Subtype.val:U→P) '' s=Pos := by
    ext x
    exact ⟨fun ⟨y,hy,he⟩↦he ▸ hy,fun h↦⟨⟨x,h.1⟩,h,rfl⟩⟩
  have hs : Dense s := hI.dense_iff.mpr (fun x↦him.symm ▸ hD x.property)
  have hDenseEq : EqOn (K₂∘r) (fun x↦K₁ (r x)*K₀ (r x)) s := by
    intro x hx
    have hT : x.val∈(e₀).target := x.property.1.1
    have hf := actualOriginalStockGaugeChart_free_iff_positive φ ν A₀ ((e₀).symm x.val) ((e₀).map_target hT)
    change ActualGaugeOriginalPointFree φ.action ((e₀) ((e₀).symm x.val))↔(e₀).symm x.val∈ActualStockPositiveAxes I₀ J₀ at hf
    have hid : (e₀) ((e₀).symm x.val)=x.val := (e₀).right_inv hT
    have hFree : ActualGaugeOriginalPointFree φ.action x.val := hid ▸
      hf.mpr (show (e₀).symm x.val∈ActualStockPositiveAxes I₀ J₀ from (show x.val∈Pos from hx).2)
    have hSame : φ.action (K₂ (r x)) x.val=φ.action (K₁ (r x)*K₀ (r x)) x.val := by
      rw [←hAct₂ x,φ.mul,←hAct₀ x,←hAct₁ x]
      exact hComp x.property
    have hFix : φ.action ((K₂ (r x))⁻¹*(K₁ (r x)*K₀ (r x))) x.val=x.val := by
      rw [φ.mul,←hSame,←φ.mul,inv_mul_cancel,φ.one]
    exact inv_mul_eq_one.mp (hFree _ hFix)
  have he : (K₂∘r)=(fun x↦K₁ (r x)*K₀ (r x)) :=
    Continuous.ext_on hs (hK₂.comp hR) ((hK₁.comp hR).mul (hK₀.comp hR)) hDenseEq
  refine ⟨hK₀,hK₁,hK₂,?_,hAct₀,hAct₁,hAct₂⟩
  intro v
  obtain ⟨x,hx,hr⟩ := v.property
  let x' : U := ⟨x,hx⟩
  have hv : r x'=v := Subtype.ext hr
  have h := congrFun he x'
  change K₂ (r x')=K₁ (r x')*K₀ (r x') at h
  rwa [hv] at h

#print axioms actualMarkedNativeCechEdgePhase_continuous
#print axioms actualCrossMarkedNativeCechPhase
end CannasHarness.Chapter28ActualCrossMarkedNativeCechPhases
