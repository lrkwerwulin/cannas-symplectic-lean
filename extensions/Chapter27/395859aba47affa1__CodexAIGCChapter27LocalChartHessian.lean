import CannasHarness.CodexAIGCChapter27NativeRangeHessian
import CannasHarness.CodexAIGCChapter27CriticalHessianChain

/-! Hessian of the actual scalar moment component in a genuine local
smooth product chart, compared to its preferred-chart Hessian. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set Filter ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27LocalChartHessian

open Ch27MomentComponentChartHessian Ch27CriticalHessianChain
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup

variable {E M U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

omit [FiniteDimensional ℝ E] in
theorem critical_hessian_in_local_chart
    (H : M → ℝ) (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H) (p : M)
    (hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p) = 0)
    (κ : OpenPartialHomeomorph M U) (hpκ : p ∈ κ.source)
    (hκs : ContMDiffOn 𝓘(ℝ,U) 𝓘(ℝ,E) ∞ (κ.symm : U → M) κ.target)
    (u v : U) :
    let e := chartAt E p
    let g := (e : M → E) ∘ (κ.symm : U → M)
    let f := H ∘ (e.symm : E → M)
    let x := κ p
    fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : U → M))) x u v =
      fderiv ℝ (fderiv ℝ f) (e p) (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  let e := chartAt E p
  let g := (e : M → E) ∘ (κ.symm : U → M)
  let f := H ∘ (e.symm : E → M)
  let x := κ p
  have he : p ∈ e.source := mem_chart_source E p
  have hex : e p ∈ e.target := e.map_source he
  have hx : x ∈ κ.target := κ.map_source hpκ
  have hxp : κ.symm x = p := κ.left_inv hpκ
  have hgx : g x = e p := congrArg (fun q : M ↦ e q) hxp
  have hκat := hκs.contMDiffAt (κ.open_target.mem_nhds hx)
  have heAt : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e : M → E) (κ.symm x) := by
    rw [hxp]
    exact contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds he)
  have hg : ContDiffAt ℝ ∞ g x := (heAt.comp x hκat).contDiffAt
  have hes : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e.symm : E → M) (e p) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hex)
  have hf : ContDiffAt ℝ ∞ f (g x) := by
    rw [hgx]
    exact ((hH.contMDiffAt (x := e.symm (e p))).comp (e p) hes).contDiffAt
  have hxNear : ∀ᶠ y in 𝓝 x, κ.symm y ∈ e.source := by
    apply hκat.continuousAt.eventually
    exact e.open_source.mem_nhds (hxp.symm ▸ he)
  have hloc : H ∘ (κ.symm : U → M) =ᶠ[𝓝 x] f ∘ g := by
    filter_upwards [hxNear] with y hy
    change H (κ.symm y) = H (e.symm (e (κ.symm y)))
    rw [e.left_inv hy]
  have hfzero : fderiv ℝ f (g x) = 0 := by
    rw [hgx]
    have h' := mfderiv_comp (e p) (hH.mdifferentiableAt (x := e.symm (e p)) (by simp))
      (hes.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, e.left_inv he] at h'
    change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p : E →L[ℝ] ℝ) = 0 at hp
    change fderiv ℝ f (e p) =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p : E →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e.symm : E → M) (e p) : E →L[ℝ] E) at h'
    rw [hp, ContinuousLinearMap.zero_comp] at h'
    exact h'
  have h₁ : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
  have h₂ : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h21 : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) := h₂
  have hf₂ := (hf.fderiv_right h21).differentiableAt_one
  have hg₂ := (hg.fderiv_right h21).differentiableAt_one
  have hfNear := ((hf.of_le h₁).eventually (by simp)).mono fun _ h ↦ h.differentiableAt_one
  have hgNear := ((hg.of_le h₁).eventually (by simp)).mono fun _ h ↦ h.differentiableAt_one
  have hfNear' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (g y) :=
    hg.continuousAt.eventually hfNear
  have hh := hessian_of_eventuallyEq_comp_at_critical _ f g x hloc
    (hfNear'.and hgNear) hf₂ hg₂ hfzero u v
  change fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : U → M))) x u v =
    fderiv ℝ (fderiv ℝ f) (e p) (fderiv ℝ g x u) (fderiv ℝ g x v)
  rw [hgx] at hh
  exact hh

theorem actualMomentHessian_in_local_chart (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0)
      (κ : OpenPartialHomeomorph M U) (_hpκ : p ∈ κ.source)
      (_hκs : ContMDiffOn 𝓘(ℝ,U) 𝓘(ℝ,E) ∞ (κ.symm : U → M) κ.target) (u v : U),
    let e := chartAt E p
    let g := (e : M → E) ∘ (κ.symm : U → M)
    let x := κ p
    fderiv ℝ (fderiv ℝ (fun z : U ↦ μ (κ.symm z) X)) x u v =
      fderiv ℝ (fderiv ℝ (componentInChart μ X p)) (e p)
        (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X p hp κ hpκ hκs u v
  let L : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hM : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q : M ↦ μ q X) :=
    L.contDiff.contMDiff.comp hm.smooth
  exact critical_hessian_in_local_chart _ hM p hp κ hpκ hκs u v

end CannasHarness.Smooth.Ch27LocalChartHessian
