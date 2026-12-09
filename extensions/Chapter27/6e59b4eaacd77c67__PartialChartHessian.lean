import CannasHarness.ActualPartialC2Coordinate
import CannasHarness.CodexAIGCChapter27CriticalHessianChain
import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch27PartialChartHessian

open Ch27CriticalHessianChain Ch27ActualPartialC2Coordinate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual inverse of a normalized open C² rechart also has
derivative the identity at the center. -/
theorem inverse_fderiv_eq_id (e : OpenPartialHomeomorph E E)
    (h0 : (0 : E) ∈ e.source) (he0 : e 0 = 0)
    (he : HasFDerivAt e (ContinuousLinearMap.id ℝ E) 0)
    (hi : DifferentiableAt ℝ e.symm 0) :
    fderiv ℝ e.symm 0 = ContinuousLinearMap.id ℝ E := by
  have ht : (0 : E) ∈ e.target := he0 ▸ e.map_source h0
  have hinv0 : e.symm 0 = 0 := (congrArg e.symm he0).symm.trans (e.left_inv h0)
  have hok : (fun y ↦ e (e.symm y)) =ᶠ[𝓝 (0 : E)] id := by
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    exact e.right_inv hy
  have ha : HasFDerivAt e (ContinuousLinearMap.id ℝ E) (e.symm 0) := by
    rw [hinv0]
    exact he
  have hc := (ha.comp (0 : E) hi.hasFDerivAt).congr_of_eventuallyEq hok.symm
  rw [ContinuousLinearMap.id_comp] at hc
  exact hc.fderiv.symm.trans (hasFDerivAt_id (0 : E)).fderiv

/-- For the genuine normalized local coordinate of a level, the existing
critical Hessian is unchanged in the new ambient coordinates. -/
theorem hessian_in_normalized_partial_chart
    (e : OpenPartialHomeomorph E E) (h : E → ℝ) (U : Set E)
    (hU : IsOpen U) (hes : e.source ⊆ U)
    (h0 : (0 : E) ∈ e.source) (he0 : e 0 = 0)
    (he : HasFDerivAt e (ContinuousLinearMap.id ℝ E) 0)
    (hi : ContDiffOn ℝ 2 e.symm e.target) (hh : ContDiffOn ℝ 2 h U)
    (hcrit : fderiv ℝ h 0 = 0) (u v : E) :
    fderiv ℝ (fderiv ℝ (h ∘ e.symm)) 0 u v = fderiv ℝ (fderiv ℝ h) 0 u v := by
  have ht : (0 : E) ∈ e.target := he0 ▸ e.map_source h0
  have hinv0 : e.symm 0 = 0 := (congrArg e.symm he0).symm.trans (e.left_inv h0)
  have h2e (y : E) (hy : y ∈ e.target) : ContDiffAt ℝ 2 e.symm y :=
    (hi y hy).contDiffAt (e.open_target.mem_nhds hy)
  have h2h (y : E) (hy : y ∈ U) : ContDiffAt ℝ 2 h y :=
    (hh y hy).contDiffAt (hU.mem_nhds hy)
  have hNear : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℝ h (e.symm z) ∧
      DifferentiableAt ℝ e.symm z := by
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    exact ⟨(h2h _ (hes (e.map_target hy))).differentiableAt (by simp),
      (h2e _ hy).differentiableAt (by simp)⟩
  have hder := inverse_fderiv_eq_id e h0 he0 he hNear.self_of_nhds.2
  have hf₂ : DifferentiableAt ℝ (fderiv ℝ h) (e.symm 0) :=
    ((h2h _ (hes (e.map_target ht))).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hg₂ : DifferentiableAt ℝ (fderiv ℝ e.symm) (0 : E) :=
    ((h2e _ ht).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hcrit' : fderiv ℝ h (e.symm 0) = 0 := by rw [hinv0, hcrit]
  rw [hessian_comp_at_critical h e.symm 0 hNear hf₂ hg₂ hcrit' u v, hinv0, hder]
  rfl

end CannasHarness.Smooth.Ch27PartialChartHessian
