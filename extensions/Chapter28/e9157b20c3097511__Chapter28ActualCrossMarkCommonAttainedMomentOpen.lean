import CannasHarness.Chapter28ActualOriginalWindowMeridianSection
import CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualCrossMarkCommonAttainedMomentOpen
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
open CannasHarness.Chapter28ActualOriginalWindowMeridianSection

variable {I J I' J' N E M:Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N

/-- Exact attained intersection by a *same original witness*:
that value lies in the new image precisely when the continuous
canonical original meridian belongs to the other invariant set. -/
theorem actualOriginalGaugeCommonMoment_meridian_preimage
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ) (b:T)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (Z:Set M) (hZ:∀g:G,∀q∈Z,ψ.action g q∈Z) :
    let W := actualOriginalGaugeChartWindow A.affine.nativeChart b
    let s := actualOriginalGaugeWindowMeridian ψ μ A b
    (Subtype.val : (μ '' W)→V) ⁻¹' (μ '' (W∩Z))=s ⁻¹' Z := by
  intro W s
  have hS := (actualOriginalGaugeWindowMeridian_section ψ μ hInv A b hb).2
  ext v
  constructor
  · rintro ⟨q,hq,hv⟩
    obtain ⟨a,ha⟩ := actualOriginalGaugeWindowMeridian_sameOrbit ψ μ hInv A b v q hq.1 hv
    change actualOriginalGaugeWindowMeridian ψ μ A b v∈Z
    rw [ha]
    exact hZ a q hq.2
  · intro hv
    exact ⟨s v,⟨(hS v).1,hv⟩,(hS v).2⟩

/-- The actual common attained image is open relatively to each
one-sided attained image. We do not replace it by the set-theoretic
intersection of moment ranges without common original witnesses. -/
theorem actualOriginalCrossMarkCommonAttainedMoment_relativeOpen
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart I' J' ψ μ) (b:T)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q)) :
    let W₀ := actualOriginalGaugeChartWindow A.affine.nativeChart b
    let W₁ := actualOriginalGaugeChartWindow A'.affine.nativeChart b
    let U := actualOriginalCrossMarkWindow A.affine.nativeChart A'.affine.nativeChart b
    IsOpen ((Subtype.val : (μ '' W₀)→V) ⁻¹' (μ '' U)) ∧
      IsOpen ((Subtype.val : (μ '' W₁)→V) ⁻¹' (μ '' U)) := by
  intro W₀ W₁ U
  have h₀ := actualOriginalGaugeCommonMoment_meridian_preimage ψ μ hInv A b hb W₁
    (actualOriginalGaugeChartWindow_stable ψ μ A' b hb)
  have h₁ := actualOriginalGaugeCommonMoment_meridian_preimage ψ μ hInv A' b hb W₀
    (actualOriginalGaugeChartWindow_stable ψ μ A b hb)
  have hC₀ := (actualOriginalGaugeWindowMeridian_section ψ μ hInv A b hb).1
  have hC₁ := (actualOriginalGaugeWindowMeridian_section ψ μ hInv A' b hb).1
  constructor
  · change IsOpen ((Subtype.val : (μ '' W₀)→V) ⁻¹' (μ '' (W₀∩W₁)))
    exact h₀.symm ▸ (actualOriginalGaugeChartWindow_isOpen A'.affine.nativeChart b).preimage hC₀
  · change IsOpen ((Subtype.val : (μ '' W₁)→V) ⁻¹' (μ '' (W₀∩W₁)))
    rw [inter_comm W₀ W₁]
    exact h₁.symm ▸ (actualOriginalGaugeChartWindow_isOpen A.affine.nativeChart b).preimage hC₁

private theorem actualRelativeOpen_attained_ambient {V₀:Type} [TopologicalSpace V₀]
    (Y Z:Set V₀) (hZY:Z⊆Y) (h: IsOpen ((Subtype.val :Y→V₀) ⁻¹' Z)) :
    ∃O:Set V₀,IsOpen O ∧ O∩Y=Z := by
  obtain ⟨O,hO,hF⟩ := isOpen_induced_iff.mp h
  refine ⟨O,hO,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hY⟩
    have he := Set.ext_iff.mp hF (⟨x,hY⟩:Y)
    exact he.mp hx
  · intro hx
    have hY:=hZY hx
    have he := Set.ext_iff.mp hF (⟨x,hY⟩:Y)
    exact ⟨he.mpr hx,hY⟩

/-- Ordinary ambient opens realizing the two true *relative*
moment domains. Each side has exactly the attainable values of
the common original window after imposing its own ambient open. -/
theorem actualOriginalCrossMarkCommonAttainedMoment_ambientOpen
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart I' J' ψ μ) (b:T)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q)) :
    let W₀ := actualOriginalGaugeChartWindow A.affine.nativeChart b
    let W₁ := actualOriginalGaugeChartWindow A'.affine.nativeChart b
    let U := actualOriginalCrossMarkWindow A.affine.nativeChart A'.affine.nativeChart b
    ∃O₀ O₁:Set V,IsOpen O₀ ∧ IsOpen O₁ ∧
      O₀∩(μ '' W₀)=μ '' U ∧ O₁∩(μ '' W₁)=μ '' U := by
  intro W₀ W₁ U
  obtain ⟨h₀,h₁⟩ := actualOriginalCrossMarkCommonAttainedMoment_relativeOpen ψ μ hInv A A' b hb
  obtain ⟨O₀,hO₀,he₀⟩ := actualRelativeOpen_attained_ambient (μ '' W₀) (μ '' U) (image_mono inter_subset_left) h₀
  obtain ⟨O₁,hO₁,he₁⟩ := actualRelativeOpen_attained_ambient (μ '' W₁) (μ '' U) (image_mono inter_subset_right) h₁
  exact ⟨O₀,O₁,hO₀,hO₁,he₀,he₁⟩

#print axioms actualOriginalGaugeCommonMoment_meridian_preimage
#print axioms actualOriginalCrossMarkCommonAttainedMoment_relativeOpen
#print axioms actualOriginalCrossMarkCommonAttainedMoment_ambientOpen
end CannasHarness.Chapter28ActualCrossMarkCommonAttainedMomentOpen
