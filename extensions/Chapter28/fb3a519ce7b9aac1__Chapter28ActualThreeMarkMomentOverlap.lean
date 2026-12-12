import CannasHarness.Chapter28ActualCrossMarkCommonAttainedMomentOpen

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualOriginalWindowMeridianSection
open CannasHarness.Chapter28ActualCrossMarkCommonAttainedMomentOpen

variable {X:Type} [TopologicalSpace X]

/-- A witness for a neighborhood in the stated relative domain,
not an ambient interior point of the attained moment cone. -/
def ActualPhysicalRelativeNeighborhood (Y:Set X) (q:X) (D:Set X) : Prop :=
  ∃O:Set X,IsOpen O ∧ q∈O ∧ O∩Y⊆D

theorem ActualPhysicalRelativeNeighborhood.restrict
    {Y Z D:Set X} {q:X} (h:ActualPhysicalRelativeNeighborhood Y q D) (hZY:Z⊆Y) :
    ActualPhysicalRelativeNeighborhood Z q D := by
  obtain ⟨O,ho,hq,h⟩ := h
  exact ⟨O,ho,hq,fun _ hz↦h ⟨hz.1,hZY hz.2⟩⟩

theorem ActualPhysicalRelativeNeighborhood.inter
    {Y D D':Set X} {q:X} (h:ActualPhysicalRelativeNeighborhood Y q D)
    (h':ActualPhysicalRelativeNeighborhood Y q D') : ActualPhysicalRelativeNeighborhood Y q (D∩D') := by
  obtain ⟨O,ho,hq,hs⟩ := h
  obtain ⟨O',ho',hq',hs'⟩ := h'
  exact ⟨O∩O',ho.inter ho',⟨hq,hq'⟩,fun _ ht↦⟨hs ⟨ht.1.1,ht.2⟩,hs' ⟨ht.1.2,ht.2⟩⟩⟩

theorem ActualPhysicalRelativeNeighborhood.from_openCut
    {Y Z D O:Set X} {q:X} (h:ActualPhysicalRelativeNeighborhood Z q D)
    (ho:IsOpen O) (he:O∩Y=Z) (hq:q∈Z) : ActualPhysicalRelativeNeighborhood Y q D := by
  obtain ⟨P,hp,hqp,hs⟩ := h
  have hqo : q∈O := (show q∈O∩Y from he.symm ▸ hq).1
  exact ⟨P∩O,hp.inter ho,⟨hqp,hqo⟩,fun x hx↦hs ⟨hx.1.1,he ▸ (show x∈O∩Y from ⟨hx.1.2,hx.2⟩)⟩⟩

theorem ActualPhysicalRelativeNeighborhood.mem
    {Y D:Set X} {q:X} (h:ActualPhysicalRelativeNeighborhood Y q D) (hq:q∈Y) : q∈D := by
  obtain ⟨_,_,hn,hs⟩ := h
  exact hs ⟨hn,hq⟩

variable {I₀ J₀ I₁ J₁ I₂ J₂ N E M:Type}
  [Fintype I₀] [Fintype J₀] [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N

/-- Cut the image of a single literal comparison window by any
open invariant original constraint using its exact original meridian.
This does not require connectedness of ambient moment fibers. -/
theorem actualOriginalGaugeAttainedWindow_openCut
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ ψ μ) (b:T)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (Z:Set M) (hZ:IsOpen Z) (hZG:∀g:G,∀q∈Z,ψ.action g q∈Z) :
    let W := actualOriginalGaugeChartWindow A.affine.nativeChart b
    ∃O:Set V,IsOpen O ∧ O∩(μ '' W)=μ '' (W∩Z) := by
  intro W
  have h := actualOriginalGaugeCommonMoment_meridian_preimage ψ μ hInv A b hb Z hZG
  have hs := (actualOriginalGaugeWindowMeridian_section ψ μ hInv A b hb).1
  have hopen : IsOpen ((Subtype.val : (μ '' W)→V) ⁻¹' (μ '' (W∩Z))) :=
    h.symm ▸ hZ.preimage hs
  obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp hopen
  refine ⟨O,ho,?_⟩
  ext v
  constructor
  · rintro ⟨hv,hW⟩
    exact (Set.ext_iff.mp he (⟨v,hW⟩:μ '' W)).mp hv
  · intro hv
    have hW : v∈μ '' W := image_mono inter_subset_left hv
    exact ⟨(Set.ext_iff.mp he (⟨v,hW⟩:μ '' W)).mpr hv,hW⟩

/-- Composition of two genuinely witnessed constraints *inside the
same original one-sided chart* produces a common original witness.
An intersection of two abstract original chart ranges alone is
not used and need not imply this result. -/
theorem actualOriginalGaugeAttainedWindow_intersect_in_one_window
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ ψ μ) (b:T)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (Z Z':Set M) (hZ:∀g:G,∀q∈Z,ψ.action g q∈Z) (hZ':∀g:G,∀q∈Z',ψ.action g q∈Z') :
    let W := actualOriginalGaugeChartWindow A.affine.nativeChart b
    μ '' (W∩(Z∩Z'))=(μ '' (W∩Z))∩(μ '' (W∩Z')) := by
  intro W
  let s := actualOriginalGaugeWindowMeridian ψ μ A b
  have hs := (actualOriginalGaugeWindowMeridian_section ψ μ hInv A b hb).2
  ext v
  constructor
  · intro h
    have h₀ : W∩(Z∩Z')⊆W∩Z := fun _ hx↦⟨hx.1,hx.2.1⟩
    have h₁ : W∩(Z∩Z')⊆W∩Z' := fun _ hx↦⟨hx.1,hx.2.2⟩
    exact ⟨image_mono h₀ h,image_mono h₁ h⟩
  · rintro ⟨h₀,h₁⟩
    have hv : v∈μ '' W := image_mono inter_subset_left h₀
    let y : μ '' W := ⟨v,hv⟩
    have hz : s y∈Z := by
      have h := actualOriginalGaugeCommonMoment_meridian_preimage ψ μ hInv A b hb Z hZ
      change y∈s ⁻¹' Z
      rw [←h]
      exact h₀
    have hz' : s y∈Z' := by
      have h := actualOriginalGaugeCommonMoment_meridian_preimage ψ μ hInv A b hb Z' hZ'
      change y∈s ⁻¹' Z'
      rw [←h]
      exact h₁
    exact ⟨s y,⟨(hs y).1,hz,hz'⟩,(hs y).2⟩

/-- Three differently marked original windows impose three actual
physical constraints on the same original comparison. For each
one-sided image there is a genuine ambient cut realizing the true
triple image, independently of whether it is nonempty. -/
theorem actualOriginalThreeGaugeWindows_ambientOpen
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ ψ μ)
    (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ ψ μ)
    (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ ψ μ) (b:T)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q)) :
    let W₀ := actualOriginalGaugeChartWindow A₀.affine.nativeChart b
    let W₁ := actualOriginalGaugeChartWindow A₁.affine.nativeChart b
    let W₂ := actualOriginalGaugeChartWindow A₂.affine.nativeChart b
    let Y := μ '' (W₀∩(W₁∩W₂))
    ∃O₀ O₁ O₂:Set V,IsOpen O₀ ∧ IsOpen O₁ ∧ IsOpen O₂ ∧
      O₀∩(μ '' W₀)=Y ∧ O₁∩(μ '' W₁)=Y ∧ O₂∩(μ '' W₂)=Y := by
  intro W₀ W₁ W₂ Y
  have hO₀ := actualOriginalGaugeChartWindow_isOpen A₀.affine.nativeChart b
  have hO₁ := actualOriginalGaugeChartWindow_isOpen A₁.affine.nativeChart b
  have hO₂ := actualOriginalGaugeChartWindow_isOpen A₂.affine.nativeChart b
  have hS₀ := actualOriginalGaugeChartWindow_stable ψ μ A₀ b hb
  have hS₁ := actualOriginalGaugeChartWindow_stable ψ μ A₁ b hb
  have hS₂ := actualOriginalGaugeChartWindow_stable ψ μ A₂ b hb
  obtain ⟨O₀,h₀,e₀⟩ := actualOriginalGaugeAttainedWindow_openCut ψ μ hInv A₀ b hb (W₁∩W₂)
    (hO₁.inter hO₂) (fun g x hx↦⟨hS₁ g x hx.1,hS₂ g x hx.2⟩)
  obtain ⟨O₁,h₁,e₁⟩ := actualOriginalGaugeAttainedWindow_openCut ψ μ hInv A₁ b hb (W₀∩W₂)
    (hO₀.inter hO₂) (fun g x hx↦⟨hS₀ g x hx.1,hS₂ g x hx.2⟩)
  obtain ⟨O₂,h₂,e₂⟩ := actualOriginalGaugeAttainedWindow_openCut ψ μ hInv A₂ b hb (W₀∩W₁)
    (hO₀.inter hO₁) (fun g x hx↦⟨hS₀ g x hx.1,hS₁ g x hx.2⟩)
  have E₁ : W₁∩(W₀∩W₂)=W₀∩(W₁∩W₂) := inter_left_comm _ _ _
  have E₂ : W₂∩(W₀∩W₁)=W₀∩(W₁∩W₂) := by
    ext x
    exact ⟨fun hx↦⟨hx.2.1,hx.2.2,hx.1⟩,fun hx↦⟨hx.2.2,hx.1,hx.2.1⟩⟩
  refine ⟨O₀,O₁,O₂,h₀,h₁,h₂,e₀,?_,?_⟩
  · exact e₁.trans (congrArg (fun Z:Set M↦μ '' Z) E₁)
  · exact e₂.trans (congrArg (fun Z:Set M↦μ '' Z) E₂)

omit [TopologicalSpace X] in
/-- One of the same original ambient cuts restricts any intermediate
true pair image. This identifies the relative topology for restriction
of a pairwise germ to the actual triple domain. -/
theorem actualMomentOpenCut_intermediate
    (Y Z P O:Set X) (hYP:Y⊆P) (hPZ:P⊆Z) (h:O∩Z=Y) :
    O∩P=Y := by
  apply le_antisymm
  · rw [←h]
    exact fun _ hx↦⟨hx.1,hPZ hx.2⟩
  · intro x hx
    exact ⟨(show x∈O∩Z from h.symm ▸ hx).1,hYP hx⟩

#print axioms actualOriginalGaugeAttainedWindow_openCut
#print axioms actualOriginalGaugeAttainedWindow_intersect_in_one_window
#print axioms actualOriginalThreeGaugeWindows_ambientOpen
#print axioms actualMomentOpenCut_intermediate
end CannasHarness.Chapter28ActualThreeMarkMomentOverlap
