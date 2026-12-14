import CannasHarness.Chapter28NativeScalarHeightLevelSliceJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2350000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeScalarHeightLevelOverlap
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]
variable {h : N → ℝ} {p₁ p₂ : N}
local notation "IE" => 𝓘(ℝ,E)
local notation "L₁" => nativeScalarHeightLevel h p₁
local notation "L₂" => nativeScalarHeightLevel h p₂
local notation "K₁" => NativeScalarHeightKernel (E:=E) h p₁
local notation "K₂" => NativeScalarHeightKernel (E:=E) h p₂
local notation "I₁" => 𝓘(ℝ,K₁)
local notation "I₂" => 𝓘(ℝ,K₂)

/-- The actual point-preserving identification of the two inherited
level subtypes at an equal original height, without identifying centers. -/
def nativeScalarHeightLevelSame (he : h p₁ = h p₂) : L₁ ≃ₜ L₂ :=
  Homeomorph.setCongr <| by
    ext x
    change h x = h p₁ ↔ h x = h p₂
    rw [he]

def nativeScalarHeightLevelSameWindow (he : h p₁ = h p₂) : OpenPartialHomeomorph L₁ L₂ :=
  letI : Nonempty L₁ := ⟨⟨p₁,rfl⟩⟩
  (nativeScalarHeightLevelSame he).toOpenPartialHomeomorph

variable (A₁ : NativeScalarHeightLocalChart (E:=E) h p₁)
  (B₁ : NativeScalarHeightLevelSlice A₁)
  (A₂ : NativeScalarHeightLocalChart (E:=E) h p₂)
  (B₂ : NativeScalarHeightLevelSlice A₂)
  (he : h p₁ = h p₂)

/-- The actual forward and reverse maps on the true level overlap;
each model is the native scalar kernel at its own chart center. -/
def nativeScalarHeightLevelTransition : OpenPartialHomeomorph K₁ K₂ :=
  (B₁.chart.symm.trans (nativeScalarHeightLevelSameWindow he)).trans B₂.chart

local notation "T" => nativeScalarHeightLevelTransition A₁ B₁ A₂ B₂ he
local notation "P₁" => (fun u : K₁ => (B₁.chart.symm u : N))
local notation "P₂" => (fun w : K₂ => (B₂.chart.symm w : N))

theorem nativeScalarHeightLevelTransition_source :
    (T).source = B₁.chart.target ∩ P₁ ⁻¹' A₂.chart.source := by
  unfold nativeScalarHeightLevelTransition
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source,B₂.source_eq]
  change (B₁.chart.target ∩ (B₁.chart.symm : K₁ → L₁) ⁻¹' univ) ∩
    (P₁ ⁻¹' A₂.chart.source) = _
  simp

theorem nativeScalarHeightLevelTransition_target :
    (T).target = B₂.chart.target ∩ P₂ ⁻¹' A₁.chart.source := by
  unfold nativeScalarHeightLevelTransition
  rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target,B₁.source_eq]
  change B₂.chart.target ∩ (B₂.chart.symm : K₂ → L₂) ⁻¹'
    (univ ∩ ((Subtype.val : L₂ → N) ⁻¹' A₁.chart.source)) = _
  rw [univ_inter]
  rfl

theorem nativeScalarHeightLevelTransition_apply (u : K₁) :
    T u = (A₂.chart (P₁ u)).2 :=
  B₂.forward_readout _

theorem nativeScalarHeightLevelTransition_symm_apply (w : K₂) :
    (T).symm w = (A₁.chart (P₂ w)).2 :=
  B₁.forward_readout _

/-- On the actual transition source, the two parameters return to
the very same original manifold point. -/
theorem nativeScalarHeightLevelTransition_base (u : K₁) (hu : u ∈ (T).source) :
    P₂ (T u) = P₁ u := by
  let x := nativeScalarHeightLevelSame he (B₁.chart.symm u)
  have hx : x ∈ B₂.chart.source := by
    rw [B₂.source_eq]
    exact ((nativeScalarHeightLevelTransition_source A₁ B₁ A₂ B₂ he) ▸ hu).2
  exact congrArg Subtype.val (B₂.chart.left_inv hx)

/-- Same-point readout in both actual charts, verified against their
literal underlying points rather than an assumed coordinate relation. -/
theorem nativeScalarHeightLevelTransition_of_common (x₁ : L₁) (x₂ : L₂)
    (h₁ : x₁ ∈ B₁.chart.source) (h₂ : x₂ ∈ B₂.chart.source) (hx : (x₁:N) = (x₂:N)) :
    B₁.chart x₁ ∈ (T).source ∧ T (B₁.chart x₁) = B₂.chart x₂ := by
  have hB : P₁ (B₁.chart x₁) = (x₁:N) := congrArg Subtype.val (B₁.chart.left_inv h₁)
  have h₂' : (x₂:N) ∈ A₂.chart.source := by
    rw [B₂.source_eq] at h₂
    exact h₂
  constructor
  · rw [nativeScalarHeightLevelTransition_source]
    refine ⟨B₁.chart.map_source h₁,?_⟩
    change P₁ (B₁.chart x₁) ∈ A₂.chart.source
    rw [hB,hx]
    exact h₂'
  · rw [nativeScalarHeightLevelTransition_apply,hB,hx,B₂.forward_readout]

/-- Each genuine chart change is native C∞ on its exact true open
source, and the actual inverse on its exact open target. -/
theorem nativeScalarHeightLevelTransition_smooth :
    ContMDiffOn I₁ I₂ ∞ T (T).source ∧ ContMDiffOn I₂ I₁ ∞ (T).symm (T).target := by
  have hP₁ := nativeScalarHeightLevelSlice_parameter_contMDiffOn A₁ B₁
  have hP₂ := nativeScalarHeightLevelSlice_parameter_contMDiffOn A₂ B₂
  have hf (u : K₁) (hu : u ∈ (T).source) :
      u ∈ B₁.chart.target ∧ P₁ u ∈ A₂.chart.source := by
    rw [nativeScalarHeightLevelTransition_source] at hu
    exact hu
  have hg (w : K₂) (hw : w ∈ (T).target) :
      w ∈ B₂.chart.target ∧ P₂ w ∈ A₁.chart.source := by
    rw [nativeScalarHeightLevelTransition_target] at hw
    exact hw
  let r₁ : ℝ × K₁ →L[ℝ] K₁ := ContinuousLinearMap.snd ℝ ℝ K₁
  let r₂ : ℝ × K₂ →L[ℝ] K₂ := ContinuousLinearMap.snd ℝ ℝ K₂
  have hs₁ : ContMDiff 𝓘(ℝ,ℝ × K₁) I₁ ∞ r₁ := r₁.contDiff.contMDiff
  have hs₂ : ContMDiff 𝓘(ℝ,ℝ × K₂) I₂ ∞ r₂ := r₂.contDiff.contMDiff
  have hC₁ := A₂.forward_smooth.comp (hP₁.mono (fun u hu => (hf u hu).1))
    (fun u hu => (hf u hu).2)
  have hC₂ := A₁.forward_smooth.comp (hP₂.mono (fun w hw => (hg w hw).1))
    (fun w hw => (hg w hw).2)
  exact ⟨(hs₂.comp_contMDiffOn hC₁).congr (fun u _ =>
      nativeScalarHeightLevelTransition_apply A₁ B₁ A₂ B₂ he u),
    (hs₁.comp_contMDiffOn hC₂).congr (fun w _ =>
      nativeScalarHeightLevelTransition_symm_apply A₁ B₁ A₂ B₂ he w)⟩

/-- The derivative of the actual chart transition is invertible and
intertwines the two genuine ambient-valued slice jets. -/
theorem nativeScalarHeightLevelTransition_jet (u : K₁) (hu : u ∈ (T).source) :
    let d : K₁ →L[ℝ] K₂ := mfderiv I₁ I₂ T u
    Function.Bijective d ∧ (nativeScalarHeightLevelSliceJet A₂ B₂ (T u)).comp d =
      nativeScalarHeightLevelSliceJet A₁ B₁ u := by
  let d : K₁ →L[ℝ] K₂ := mfderiv I₁ I₂ T u
  have hs := nativeScalarHeightLevelTransition_smooth A₁ B₁ A₂ B₂ he
  have hD : (T).MDifferentiable I₁ I₂ :=
    ⟨fun _ h => (hs.1 _ h).mdifferentiableWithinAt (by simp),
      fun _ h => (hs.2 _ h).mdifferentiableWithinAt (by simp)⟩
  have h1 : u ∈ B₁.chart.target :=
    ((nativeScalarHeightLevelTransition_source A₁ B₁ A₂ B₂ he) ▸ hu).1
  have h2 : T u ∈ B₂.chart.target :=
    ((nativeScalarHeightLevelTransition_target A₁ B₁ A₂ B₂ he) ▸ (T).map_source hu).1
  have hP₂ := (nativeScalarHeightLevelSlice_hasMFDerivAt A₂ B₂ (T u) h2).mdifferentiableAt.hasMFDerivAt
  have hEq : P₁ =ᶠ[𝓝 u] P₂ ∘ T := by
    filter_upwards [(T).open_source.mem_nhds hu] with v hv
    exact (nativeScalarHeightLevelTransition_base A₁ B₁ A₂ B₂ he v hv).symm
  have hC := ((hP₂.comp u (hD.mdifferentiableAt hu).hasMFDerivAt).congr_of_eventuallyEq hEq).mfderiv
  have h1D : HasMFDerivAt I₁ IE P₁ u (nativeScalarHeightLevelSliceJet A₁ B₁ u) :=
    (nativeScalarHeightLevelSlice_hasMFDerivAt A₁ B₁ u h1).mdifferentiableAt.hasMFDerivAt
  exact ⟨hD.mfderiv_bijective hu,hC.symm.trans h1D.mfderiv⟩

#print axioms nativeScalarHeightLevelSame
#print axioms nativeScalarHeightLevelTransition_source
#print axioms nativeScalarHeightLevelTransition_target
#print axioms nativeScalarHeightLevelTransition_base
#print axioms nativeScalarHeightLevelTransition_of_common
#print axioms nativeScalarHeightLevelTransition_smooth
#print axioms nativeScalarHeightLevelTransition_jet
end CannasHarness.Chapter28NativeScalarHeightLevelOverlap
