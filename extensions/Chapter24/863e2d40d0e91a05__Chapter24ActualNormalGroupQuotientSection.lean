import CannasHarness.Chapter24ActualNormalGroupQuotientSlice

/-! The original structure group projection has true smooth local
sections through every given representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualNormalGroupQuotientSection

open Ch24ActualNormalGroupQuotientSlice

open Ch24NativeNormalResidualDual Ch24ActualNativeSliceParameter

variable {C D H G : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H)

local notation "ID" => 𝓘(ℝ,D)
local notation "IH" => 𝓘(ℝ,H)
local notation "p" => (QuotientGroup.mk' N : G →* (G ⧸ N))
local notation "T" => quotientIdentitySection N e.surjProjection

local notation "σ" => actualNormalGroupQuotientSlice N e
local notation "QG" => G ⧸ N
include e

/-- At the actual identity class, the section is the actual
centered slice composed with a genuine local inverse in the native
chart of the originally supplied quotient Lie group. -/
theorem actual_normalGroupQuotient_identity_section :
    ∃ s : QG → G, s 1 = 1 ∧ ContMDiffAt IH ID ∞ s 1 ∧
      (p : G → QG) ∘ s =ᶠ[𝓝 (1 : QG)] id := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  let c := chartAt H (1 : QG)
  let a : QG → H := c
  let ξ : H → QG := p ∘ σ
  let f : H → H := a ∘ ξ
  have hξ₀ : ξ 0 = 1 := actual_normalGroupQuotientSlice_projection_center N e
  have hσ := actual_normalGroupQuotientSlice_smoothAt N e
  have hp : ContMDiff ID IH ∞ (p : G → QG) := e.smoothProjection
  have hξ : ContMDiffAt IH IH ∞ ξ 0 := hp.contMDiffAt.comp 0 hσ
  have hsrc : (1 : QG) ∈ c.source := mem_chart_source H (1 : QG)
  have hcAt : ContMDiffAt IH IH ∞ a 1 :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (1 : QG)) hsrc
  have hcAt₀ : ContMDiffAt IH IH ∞ a (ξ 0) := hξ₀.symm ▸ hcAt
  have hf : ContDiffAt ℝ ∞ f 0 := (hcAt₀.comp 0 hξ).contDiffAt
  have hf₀ : f 0 = c 1 := congrArg a hξ₀
  let dc : H ≃L[ℝ] H := (mdifferentiable_chart (I := IH) (1 : QG)).mfderiv hsrc
  let da : QG → (H →L[ℝ] H) := fun z ↦ mfderiv IH IH a z
  let dξ : H →L[ℝ] H := mfderiv IH IH ξ (0 : H)
  have hh : (mfderiv IH IH f (0 : H) : H →L[ℝ] H) = (da (ξ 0)).comp dξ :=
    mfderiv_comp (I := IH) (I' := IH) (I'' := IH) (0 : H)
      (hcAt₀.mdifferentiableAt (by simp)) (hξ.mdifferentiableAt (by simp))
  have hdξ : dξ = ContinuousLinearMap.id ℝ H :=
    actual_normalGroupQuotientSlice_projection_derivative N e
  have hda : da (ξ 0) = (dc : H →L[ℝ] H) := (congrArg da hξ₀).trans rfl
  have hd : (mfderiv IH IH f (0 : H) : H →L[ℝ] H) = (dc : H →L[ℝ] H) := by
    calc
      _ = (da (ξ 0)).comp dξ := hh
      _ = (dc : H →L[ℝ] H).comp (ContinuousLinearMap.id ℝ H) :=
        congrArg₂ (fun (A B : H →L[ℝ] H) ↦ A.comp B) hda hdξ
      _ = _ := ContinuousLinearMap.comp_id _
  rw [mfderiv_eq_fderiv] at hd
  have hd' : HasFDerivAt f (dc : H →L[ℝ] H) 0 :=
    hd ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  let J := hf.toOpenPartialHomeomorph f hd' (by simp)
  have h0J : (0 : H) ∈ J.source := hf.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have h0Image : f 0 ∈ J.target := J.map_source h0J
  have h1J : c 1 ∈ J.target := hf₀ ▸ h0Image
  have hr0 : J.symm (c 1) = 0 := by
    rw [← hf₀]
    exact J.left_inv h0J
  have hInv : ContDiffAt ℝ ∞ J.symm (c 1) :=
    hf₀ ▸ (hf.to_localInverse hd' (by simp))
  let R : QG → H := J.symm ∘ a
  have hR₀ : R 1 = 0 := hr0
  have hR : ContMDiffAt IH IH ∞ R 1 := hInv.contMDiffAt.comp 1 hcAt
  let s : QG → G := σ ∘ R
  have hs₀ : s 1 = 1 := (congrArg σ hR₀).trans (actual_normalGroupQuotientSlice_center N e)
  have hs : ContMDiffAt IH ID ∞ s 1 :=
    (hR₀.symm ▸ hσ : ContMDiffAt IH ID ∞ σ (R 1)).comp 1 hR
  refine ⟨s,hs₀,hs,?_⟩
  have hpS : ContMDiffAt IH IH ∞ ((p : G → QG) ∘ s) 1 := hp.contMDiffAt.comp 1 hs
  have hpS₀ : ((p : G → QG) ∘ s) 1 = 1 := (congrArg p hs₀).trans (map_one p)
  have hPSMem : ∀ᶠ y : QG in 𝓝 (1 : QG), ((p : G → QG) ∘ s) y ∈ c.source :=
    hpS.continuousAt.tendsto.eventually (hpS₀.symm ▸ c.open_source.mem_nhds hsrc)
  have hJMem : ∀ᶠ y : QG in 𝓝 (1 : QG), c y ∈ J.target :=
    hcAt.continuousAt.tendsto.eventually (J.open_target.mem_nhds h1J)
  filter_upwards [hPSMem,hJMem,c.open_source.mem_nhds hsrc] with y hyS hyJ hy
  apply c.injOn hyS hy
  change J (J.symm (c y)) = c y
  exact J.right_inv hyJ

/-- Left translation produces an actual smooth local section
through each specified representative of the original group. -/
theorem actual_normalGroupQuotient_localSectionThrough (g : G) :
    ∃ s : QG → G, s (p g) = g ∧ ContMDiffAt IH ID ∞ s (p g) ∧
      (p : G → QG) ∘ s =ᶠ[𝓝 (p g)] id := by
  obtain ⟨s₀,hcenter,hs₀,hproj⟩ := actual_normalGroupQuotient_identity_section N e
  let a : QG → QG := fun x ↦ (p g)⁻¹ * x
  let b : G → G := fun x ↦ g*x
  let s : QG → G := b ∘ s₀ ∘ a
  have ha : ContMDiff IH IH ∞ a := contMDiff_mul_left
  have hb : ContMDiff ID ID ∞ b := contMDiff_mul_left
  have ha₀ : a (p g) = 1 := inv_mul_cancel _
  have hs : ContMDiffAt IH ID ∞ s (p g) :=
    hb.contMDiffAt.comp (p g) ((ha₀.symm ▸ hs₀ : ContMDiffAt IH ID ∞ s₀ (a (p g))).comp
      (p g) ha.contMDiffAt)
  refine ⟨s,?_,hs,?_⟩
  · change g*s₀ (a (p g)) = g
    rw [ha₀,hcenter,mul_one]
  · have haT : Tendsto a (𝓝 (p g)) (𝓝 (1 : QG)) := ha₀ ▸ ha.continuous.continuousAt
    filter_upwards [haT.eventually hproj] with x hx
    have hx₀ : p (s₀ (a x)) = a x := hx
    change p (g*s₀ (a x)) = x
    rw [map_mul,hx₀]
    change p g*((p g)⁻¹*x) = x
    rw [← mul_assoc,mul_inv_cancel,one_mul]

theorem actual_normalGroupQuotient_localSection (y : QG) :
    ∃ s : QG → G, ContMDiffAt IH ID ∞ s y ∧
      (p : G → QG) ∘ s =ᶠ[𝓝 y] id := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨s,_,hs,hproj⟩ := actual_normalGroupQuotient_localSectionThrough N e g
  exact ⟨s,hs,hproj⟩

#print axioms actual_normalGroupQuotient_identity_section
#print axioms actual_normalGroupQuotient_localSectionThrough
#print axioms actual_normalGroupQuotient_localSection
end CannasHarness.Smooth.Ch24ActualNormalGroupQuotientSection
