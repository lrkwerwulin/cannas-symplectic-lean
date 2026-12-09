import CannasHarness.CodexAIGCChapter20BundleLegendreChart
import CannasHarness.CodexAIGCChapter11ContactAnnihilatorTopology

/-! # Joint smoothness of the total Legendre map
Cannas da Silva §20.3, PDF 131:b001–b002, forward map only. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Bundle Filter Topology

namespace CannasHarness.Smooth.Ch20Bundle

open Ch11ContactAnnihilator
open Variation.Ch19

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent 𝓘(ℝ,E)

private theorem coordinateCovector_eq_comp_chartSymm (a : M) (z : CotangentBundle E M)
    (hz : z.proj ∈ (chartAt E a).source) :
    coordinateCovector a z =
      (show E →L[ℝ] ℝ from z.snd).comp
        (mfderiv I I (chartAt E a).symm (chartAt E a z.proj)) := by
  have hd : (trivializationAt E (TangentSpace I) a).symmL ℝ z.proj =
      mfderiv I I (chartAt E a).symm (chartAt E a z.proj) := by
    simpa only [extChartAt_coe_symm, extChartAt_coe, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, mfderivWithin_univ, Function.comp_id, Function.id_comp] using
      (TangentBundle.symmL_trivializationAt («I» := 𝓘(ℝ,E)) hz)
  rw [coordinateCovector, ContinuousLinearMap.inCoordinates, hd]
  ext u
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ z.proj
    (z.snd (mfderiv I I (chartAt E a).symm (chartAt E a z.proj) u)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

/-- The actual Hom-bundle coefficient of the Legendre covector is the
jointly smooth chart vertical derivative. -/
theorem coordinateCovector_bundleLegendre (F : TangentBundle I M → ℝ)
    (a : M) (v : TangentBundle I M) (hv : v.proj ∈ (chartAt E a).source)
    (h : DifferentiableAt ℝ (fiberLagrangian F v.proj) (show E from v.snd)) :
    coordinateCovector a (bundleLegendre F v) =
      (chartLegendre F a (chartVelocity a v)).2 := by
  let e := chartAt E a
  have he : e.symm (e v.proj) = v.proj := e.left_inv hv
  have hc := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (x := a)
    (show v.proj ∈ (extChartAt I a).source from by rwa [extChartAt_source])
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    mfderivWithin_univ] at hc
  have hvel : (show E from mfderiv I I e.symm (e v.proj) (chartVelocity a v).2) = v.snd :=
    congrArg (fun A : E →L[ℝ] E ↦ A (show E from v.snd)) hc
  have hdiff : DifferentiableAt ℝ (fiberLagrangian F (e.symm (e v.proj)))
      (show E from mfderiv I I e.symm (e v.proj) (chartVelocity a v).2) := by rw [hvel, he]; exact h
  have hh := (chartLegendre_eq_actualMomentum F a (chartVelocity a v) hdiff).symm
  rw [coordinateCovector_eq_comp_chartSymm a _ hv]
  change (show E →L[ℝ] ℝ from (bundleLegendre F
    ⟨e.symm (e v.proj), mfderiv I I e.symm (e v.proj) (chartVelocity a v).2⟩).snd).comp
      (mfderiv I I e.symm (e v.proj)) = _ at hh
  have hv' : (⟨e.symm (e v.proj), mfderiv I I e.symm (e v.proj) (chartVelocity a v).2⟩ :
      TangentBundle I M) = v := Bundle.TotalSpace.ext he (heq_of_eq hvel)
  rwa [hv'] at hh

private theorem chartVelocity_contMDiffAt (v : TangentBundle I M) :
    ContMDiffAt IT 𝓘(ℝ,E × E) ∞ (chartVelocity v.proj) v := by
  let a := v.proj
  let e := chartAt E a
  have ha : a ∈ e.source := mem_chart_source E a
  have hi : ContMDiffAt IT IT ∞ (fun w : TangentBundle I M ↦ w) v := contMDiffAt_id
  obtain ⟨hp, hv⟩ := (contMDiffAt_totalSpace (f := fun w : TangentBundle I M ↦ w)).mp hi
  have he : ContMDiffAt I I ∞ e a :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas («I» := 𝓘(ℝ,E)) (n := ∞) a) ha
  have h₁ := he.comp v hp
  have h₂ : ContMDiffAt IT I ∞ (fun w : TangentBundle I M ↦ (chartVelocity a w).2) v := by
    apply hv.congr_of_eventuallyEq
    filter_upwards [hp.continuousAt (e.open_source.mem_nhds ha)] with w hw
    let T := trivializationAt E (TangentSpace I) a
    change w.proj ∈ e.source at hw
    have hT : w.proj ∈ T.baseSet := by simpa only [T, TangentBundle.trivializationAt_baseSet] using hw
    change (show E from mfderiv I I e w.proj w.snd) = (T w).2
    have hD : T.continuousLinearMapAt ℝ w.proj = mfderiv I I e w.proj := by
      simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using
        (TangentBundle.continuousLinearMapAt_trivializationAt («I» := 𝓘(ℝ,E)) hw)
    have heq := congrArg (fun L : E →L[ℝ] E ↦ L (show E from w.snd)) hD
    exact heq.symm.trans (T.continuousLinearMapAt_apply_of_mem ℝ hT w.snd)
  have hpair := h₁.prodMk h₂
  change ContMDiffAt IT ((I : ModelWithCorners ℝ E E).prod I) ∞ (chartVelocity a) v at hpair
  convert hpair using 1 <;> try rfl
  · exact heq_of_eq (modelWithCornersSelf_prod (𝕜 := ℝ) (E := E) (F := E))
  · exact heq_of_eq chartedSpaceSelf_prod.symm

/-- Joint smoothness of the actual total Legendre map, not just its
fiber restrictions. Only fiber differentiability is needed in addition
to the genuine total-space smoothness of the Lagrangian. -/
theorem bundleLegendre_contMDiff (F : TangentBundle I M → ℝ)
    (hF : ContMDiff IT 𝓘(ℝ,ℝ) ∞ F)
    (hfiber : ∀ p : M, Differentiable ℝ (fiberLagrangian F p)) :
    ContMDiff IT 𝓘(ℝ,CotangentModel E) ∞ (bundleLegendre F) := by
  intro v
  rw [modelWithCornersSelf_prod]
  refine (contMDiffAt_hom_bundle (bundleLegendre F)).mpr ⟨?_, ?_⟩
  · exact Bundle.contMDiff_proj (TangentSpace I) v
  · let a := v.proj
    let e := chartAt E a
    have hsrc : a ∈ e.source := mem_chart_source E a
    have hcv : ContMDiffAt IT 𝓘(ℝ,E × E) ∞ (chartVelocity a) v := chartVelocity_contMDiffAt v
    have hz : chartVelocity a v ∈ e.target ×ˢ (univ : Set E) :=
      ⟨e.map_source hsrc, mem_univ _⟩
    have hU : IsOpen (e.target ×ˢ (univ : Set E)) := e.open_target.prod isOpen_univ
    have hD := ((chartLegendre_contDiffOn F hF a) _ hz).contDiffAt (hU.mem_nhds hz)
    have hs := (contDiff_snd.contDiffAt.comp _ hD).contMDiffAt.comp v hcv
    apply hs.congr_of_eventuallyEq
    have hp : ContinuousAt (fun w : TangentBundle I M ↦ w.proj) v :=
      (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt
    filter_upwards [hp (e.open_source.mem_nhds hsrc)] with w hw
    exact coordinateCovector_bundleLegendre F a w hw (hfiber _ _)

#print axioms bundleLegendre_contMDiff
#print axioms coordinateCovector_bundleLegendre
end CannasHarness.Smooth.Ch20Bundle
