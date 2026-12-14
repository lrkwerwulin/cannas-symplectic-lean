import CannasHarness.Chapter24ActualFirstLevelOrbitChart

/-! Smoothness on the entire literal overlap of two true orbit
charts, without any charted-space structure on the quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOrbitCInfinityChange

open Ch24ActualFreeActionSlice Ch24ActualSaturatedInverseWindow
open Ch24ActualOrbitPatchCoordinates Ch24ActualOrbitPatchTransition

variable {C K H M F₁ F₂ : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [Group H] [TopologicalSpace H] [ChartedSpace C H]
  [TopologicalSpace M] [ChartedSpace K M]
  (α : SmoothAction C H K M)
  (B₁ : Opens F₁) (R₁ : Opens M)
  (B₂ : Opens F₂) (R₂ : Opens M)

local notation "IC" => 𝓘(ℝ,C)
local notation "IK" => 𝓘(ℝ,K)
local notation "IF₁" => 𝓘(ℝ,F₁)
local notation "IF₂" => 𝓘(ℝ,F₂)
local notation "IP₁" => 𝓘(ℝ,C × F₁)
local notation "IP₂" => 𝓘(ℝ,C × F₂)
local notation "T₁" => nativeSaturatedProductDomain (H := H) B₁
local notation "T₂" => nativeSaturatedProductDomain (H := H) B₂

/-- The true transition is smooth on every point of the exact
overlap of the original open-partial charts. The first unit
representative gives an actual lift to R₂; applying the second
native product inverse and reading its second coordinate proves
smoothness, without using any differentiability on the quotient. -/
theorem native_orbitPatch_transition_contDiffOn :
    letI := nativeActionSliceProductCharts C H F₁
    letI := nativeActionSliceProductCharts C H F₂
    ∀ (d₁ : Diffeomorph IP₁ IK T₁ R₁ ∞) (d₂ : Diffeomorph IP₂ IK T₂ R₂ ∞)
      (c₁ : NativeOrbitPatchChart α B₁ R₁ d₁.toHomeomorph)
      (c₂ : NativeOrbitPatchChart α B₂ R₂ d₂.toHomeomorph),
      (∀ g : H, α.action g '' (R₂ : Set M) = R₂) →
      ContDiffOn ℝ ∞ (c₂.chart ∘ c₁.chart.symm) (c₁.chart.symm.trans c₂.chart).source := by
  letI := nativeActionSliceProductCharts C H F₁
  letI := nativeActionSliceProductCharts C H F₂
  intro d₁ d₂ c₁ c₂ hSat
  let e := c₁.chart.symm.trans c₂.chart
  let O : Opens F₁ := ⟨e.source,e.open_source⟩
  let g : F₁ → F₂ := c₂.chart ∘ c₁.chart.symm
  have hdom (x : O) : x.val ∈ (B₁ : Set F₁) := by
    have hh : x.val ∈ c₁.chart.target := x.property.1
    rwa [c₁.target_eq] at hh
  have hOver (x : O) : c₁.chart.symm x.val ∈ c₂.chart.source := x.property.2
  let toB : O → B₁ := fun x ↦ ⟨x.val,hdom x⟩
  let iO : O → F₁ := Subtype.val
  have hiO : ContMDiff IF₁ IF₁ ∞ iO := contMDiff_subtype_val
  have htoB : ContMDiff IF₁ IF₁ ∞ toB :=
    (ContMDiff.subtypeVal_comp_iff B₁ toB).mp hiO
  let u : B₁ → T₁ := nativeOrbitUnit B₁
  have hu : ContMDiff IF₁ IP₁ ∞ u := by
    apply (ContMDiff.subtypeVal_comp_iff T₁ u).mp
    have h₀ : ContMDiff IF₁ IC ∞ (fun _ : B₁ ↦ (1 : H)) := contMDiff_const
    have h₁ : ContMDiff IF₁ IF₁ ∞ (Subtype.val : B₁ → F₁) := contMDiff_subtype_val
    let f : B₁ → H × F₁ := fun x ↦ (1,x.val)
    have hP : ContMDiff IF₁ (ModelWithCorners.prod IC IF₁) ∞ f := h₀.prodMk h₁
    change ContMDiff IF₁ IP₁ ∞ f
    let F (I : ModelWithCorners ℝ (C × F₁) (C × F₁)) : Prop := ContMDiff IF₁ I ∞ f
    have hI : F IP₁ = F (ModelWithCorners.prod IC IF₁) := congrArg F modelWithCornersSelf_prod
    exact (show F IP₁ from Eq.mp hI.symm (show F (ModelWithCorners.prod IC IF₁) from hP))
  let a : B₁ → M := (Subtype.val : R₁ → M) ∘ d₁ ∘ u
  have hiR₁ : ContMDiff IK IK ∞ (Subtype.val : R₁ → M) := contMDiff_subtype_val
  have ha : ContMDiff IF₁ IK ∞ a := hiR₁.comp (d₁.contMDiff.comp hu)
  have haR₂ (x : O) : a (toB x) ∈ (R₂ : Set M) :=
    (native_orbitPatch_transition_mem α B₁ R₁ B₂ R₂ d₁.toHomeomorph d₂.toHomeomorph c₁ c₂ hSat (toB x)).mp
      (hOver x)
  let J : O → R₂ := fun x ↦ ⟨a (toB x),haR₂ x⟩
  have hJ : ContMDiff IF₁ IK ∞ J :=
    (ContMDiff.subtypeVal_comp_iff R₂ J).mp (ha.comp htoB)
  let second : T₂ → F₂ := fun x ↦ x.val.2
  have hSnd : ContMDiff IP₂ IF₂ ∞ (Prod.snd : H × F₂ → F₂) := by
    have hh : ContMDiff (ModelWithCorners.prod IC IF₂) IF₂ ∞ (Prod.snd : H × F₂ → F₂) :=
      contMDiff_snd
    simpa only [modelWithCornersSelf_prod] using hh
  have hSec : ContMDiff IP₂ IF₂ ∞ second := hSnd.comp contMDiff_subtype_val
  let k : O → F₂ := second ∘ d₂.symm ∘ J
  have hk : ContMDiff IF₁ IF₂ ∞ k := hSec.comp (d₂.symm.contMDiff.comp hJ)
  have hEq : k = g ∘ iO := by
    funext x
    obtain ⟨hh,hChange⟩ :=
      native_orbitPatch_transition_formula α B₁ R₁ B₂ R₂ d₁.toHomeomorph d₂.toHomeomorph c₁ c₂ hSat
        (toB x) (hOver x)
    exact hChange.symm
  have hg : ContMDiff IF₁ IF₂ ∞ (g ∘ iO) := by
    rw [← hEq]
    exact hk
  change ContDiffOn ℝ ∞ g (O : Set F₁)
  intro x hx
  have hAt : ContMDiffAt IF₁ IF₂ ∞ g x :=
    contMDiffAt_subtype_iff.mp (hg (⟨x,hx⟩ : O))
  exact hAt.contDiffAt.contDiffWithinAt

#print axioms native_orbitPatch_transition_contDiffOn
end CannasHarness.Smooth.Ch24ActualOrbitCInfinityChange

