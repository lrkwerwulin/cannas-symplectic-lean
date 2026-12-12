import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeZeroVelocityGerm

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iʀ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,E)

/-- A genuine manifold-valued real curve with zero native velocity
is locally constant, using its literal chart on an actual common
open source. No global embedding or coordinate inverse is assumed. -/
theorem actualNativeCurve_zeroVelocity_eventually_constant
    (f:ℝ→M) (hF:∀s:ℝ,HasMFDerivAt Iʀ Iₘ f s (0:ℝ→L[ℝ]E)) (t:ℝ) :
    f=ᶠ[𝓝 t] fun _↦f t := by
  let a := chartAt E (f t)
  let S := f ⁻¹' a.source
  have hS : IsOpen S := a.open_source.preimage (continuous_iff_continuousAt.mpr fun s↦(hF s).1)
  have ht : t∈S := mem_chart_source E (f t)
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp hS t ht
  let γ : ℝ→E := a ∘ f
  have ha : ContMDiffOn Iₘ Iₘ ∞ a a.source := contMDiffOn_chart
  have hD (s:ℝ) (hs:s∈ball t r) : HasFDerivAt γ (0:ℝ→L[ℝ]E) s := by
    have hC := (ha (f s) (hR hs)).contMDiffAt (a.open_source.mem_nhds (hR hs))
    have h := (hC.mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hF s)
    have h' : HasMFDerivAt Iʀ Iₘ γ s (0:ℝ→L[ℝ]E) :=
      h.congr_mfderiv (by
        change (mfderiv Iₘ Iₘ a (f s):E→L[ℝ]E).comp (0:ℝ→L[ℝ]E)=0
        exact ContinuousLinearMap.comp_zero _)
    exact h'.hasFDerivAt
  have hd : DifferentiableOn ℝ γ (ball t r) := fun s hs↦(hD s hs).differentiableAt.differentiableWithinAt
  have hz : (ball t r).EqOn (fderiv ℝ γ) 0 := fun s hs↦(hD s hs).fderiv
  refine Filter.eventuallyEq_of_mem (ball_mem_nhds t hr) (fun s hs↦?_ )
  have h : γ s=γ t := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball t r).isPreconnected
    hd hz hs (mem_ball_self hr)
  exact (a.left_inv (hR hs)).symm.trans ((congrArg (a.symm : E→M) h).trans (a.left_inv ht))

#print axioms actualNativeCurve_zeroVelocity_eventually_constant
end CannasHarness.Chapter28ActualNativeZeroVelocityGerm
