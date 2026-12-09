import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.ManifoldZeroDiffConstant

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A genuine smooth function of zero manifold derivative on a connected
manifold with trivial corners is globally constant. -/
theorem eq_of_mfderiv_zero [PreconnectedSpace M] (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hz : ∀ p : M, (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p : E →L[ℝ] ℝ) = 0)
    (p q : M) : f p = f q := by
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let κ := chartAt E x
    let g := f ∘ κ.symm
    have hx : x ∈ κ.source := mem_chart_source E x
    have hxt : κ x ∈ κ.target := κ.map_source hx
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp κ.open_target (κ x) hxt
    let B := Metric.ball (κ x) r
    have hxB : κ x ∈ B := Metric.mem_ball_self hr
    have hD (y : E) (hy : y ∈ B) : HasFDerivAt g (0 : E →L[ℝ] ℝ) y := by
      have hy' : y ∈ κ.target := hB hy
      have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (κ.symm : E → M) y :=
        contMDiffOn_chart_symm.contMDiffAt (κ.open_target.mem_nhds hy')
      have h := mfderiv_comp y (hf.mdifferentiableAt (x := κ.symm y) (by simp))
        (hc.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, hz, ContinuousLinearMap.zero_comp] at h
      have hv := (hf.contMDiffAt.comp y hc).contDiffAt.differentiableAt (by simp)
      exact h ▸ hv.hasFDerivAt
    have hconst (y : E) (hy : y ∈ B) : g (κ x) = g y :=
      (convex_ball (κ x) r).is_const_of_fderivWithin_eq_zero
        (fun z hz ↦ (hD z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hD z hz).hasFDerivWithinAt.fderivWithin
          (Metric.isOpen_ball.uniqueDiffOn z hz)) hxB hy
    have hout : IsOpen (κ.source ∩ κ ⁻¹' B) := κ.isOpen_inter_preimage Metric.isOpen_ball
    filter_upwards [hout.mem_nhds ⟨hx,hxB⟩] with y hy
    have h := hconst (κ y) hy.2
    change f (κ.symm (κ x)) = f (κ.symm (κ y)) at h
    rw [κ.left_inv hx, κ.left_inv hy.1] at h
    exact h.symm
  exact hloc.apply_eq_of_preconnectedSpace p q

end CannasHarness.ManifoldZeroDiffConstant
