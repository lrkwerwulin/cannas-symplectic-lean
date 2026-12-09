import CannasHarness.CodexAIGCChapter27LocalChartHessian

/-! The derivative comparing a smooth kernel × normal chart to the
preferred chart is a genuine continuous linear equivalence. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27LocalChartDerivativeEquiv

variable {E M U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem actualChartTransition_derivativeEquiv
    (p : M) (κ : OpenPartialHomeomorph M U) (hpκ : p ∈ κ.source)
    (hκ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,U) ∞ (κ : M → U) κ.source)
    (hκs : ContMDiffOn 𝓘(ℝ,U) 𝓘(ℝ,E) ∞ (κ.symm : U → M) κ.target) :
    let e := chartAt E p
    let x := κ p
    let y := e p
    let g := (e : M → E) ∘ (κ.symm : U → M)
    let h := (κ : M → U) ∘ (e.symm : E → M)
    ∃ A : U ≃L[ℝ] E,
      A.toContinuousLinearMap = fderiv ℝ g x ∧
      A.symm.toContinuousLinearMap = fderiv ℝ h y := by
  let e := chartAt E p
  let x := κ p
  let y := e p
  let g := (e : M → E) ∘ (κ.symm : U → M)
  let h := (κ : M → U) ∘ (e.symm : E → M)
  have he : p ∈ e.source := mem_chart_source E p
  have hex : y ∈ e.target := e.map_source he
  have hx : x ∈ κ.target := κ.map_source hpκ
  have hxp : κ.symm x = p := κ.left_inv hpκ
  have hyp : e.symm y = p := e.left_inv he
  have hgx : g x = y := congrArg (fun q : M ↦ e q) hxp
  have hhy : h y = x := congrArg (fun q : M ↦ κ q) hyp
  have hκsAt := hκs.contMDiffAt (κ.open_target.mem_nhds hx)
  have hesAt : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e.symm : E → M) y :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hex)
  have heAt : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e : M → E) (κ.symm x) := by
    rw [hxp]
    exact contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds he)
  have hκAt : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,U) ∞ (κ : M → U) (e.symm y) := by
    rw [hyp]
    exact hκ.contMDiffAt (κ.open_source.mem_nhds hpκ)
  have hg : DifferentiableAt ℝ g x := (heAt.comp x hκsAt).contDiffAt.differentiableAt (by simp)
  have hh : DifferentiableAt ℝ h y := (hκAt.comp y hesAt).contDiffAt.differentiableAt (by simp)
  have hsx : ∀ᶠ z in 𝓝 x, κ.symm z ∈ e.source :=
    hκsAt.continuousAt.eventually (e.open_source.mem_nhds (hxp.symm ▸ he))
  have hsy : ∀ᶠ z in 𝓝 y, e.symm z ∈ κ.source :=
    hesAt.continuousAt.eventually (κ.open_source.mem_nhds (hyp.symm ▸ hpκ))
  have ht₁ : h ∘ g =ᶠ[𝓝 x] (id : U → U) := by
    filter_upwards [hsx, κ.open_target.mem_nhds hx] with z hz hz'
    change κ (e.symm (e (κ.symm z))) = z
    rw [e.left_inv hz, κ.right_inv hz']
  have ht₂ : g ∘ h =ᶠ[𝓝 y] (id : E → E) := by
    filter_upwards [hsy, e.open_target.mem_nhds hex] with z hz hz'
    change e (κ.symm (κ (e.symm z))) = z
    rw [κ.left_inv hz, e.right_inv hz']
  have hleft : (fderiv ℝ h y).comp (fderiv ℝ g x) = ContinuousLinearMap.id ℝ U := by
    have hc := fderiv_comp x (show DifferentiableAt ℝ h (g x) from hgx.symm ▸ hh) hg
    rw [hgx] at hc
    exact hc.symm.trans (ht₁.fderiv_eq.trans (fderiv_id))
  have hright : (fderiv ℝ g x).comp (fderiv ℝ h y) = ContinuousLinearMap.id ℝ E := by
    have hc := fderiv_comp y (show DifferentiableAt ℝ g (h y) from hhy.symm ▸ hg) hh
    rw [hhy] at hc
    exact hc.symm.trans (ht₂.fderiv_eq.trans (fderiv_id))
  let A := ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ g x) (fderiv ℝ h y) hright hleft
  exact ⟨A,rfl,rfl⟩

end CannasHarness.Smooth.Ch27LocalChartDerivativeEquiv
