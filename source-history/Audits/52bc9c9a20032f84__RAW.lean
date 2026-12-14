import CannasHarness.Chapter23ActualCircleBundleProductTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The ordinary radian-period circle with the actual zero-level
orbit quotient. In particular the conclusion is smooth on the product
manifold, not only separately in the two variables. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold

namespace CannasHarness.Ch23CircleBundleProductTransitionRAW
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleBundleCocycle
  Ch23CircleBundleProductTransition Smooth.Chapter23NativeAddCircleAtlas

local notation "P" => (2 * Real.pi)
private theorem positive_radian_period : 0 < 2 * Real.pi :=
  mul_pos (by norm_num) Real.pi_pos

theorem literal_radian_actual_full_transition
    (μ : (Fin 4 → ℝ) → ℝ) [MulAction (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0}]
    (A B : RestrictedSection P μ) (h : AddCircle (2 * Real.pi)) (y : Fin 2 → ℝ)
    (hAB : y ∈ (A.chart.symm.trans B.chart).source ∧
      y ∈ A.domain ∧ B.chart (A.chart.symm y) ∈ B.domain)
    (hBase : ContDiffAt ℝ ∞ (fun v : Fin 2 → ℝ ↦ B.chart (A.chart.symm v)) y)
    (hPhase : letI := actualAddCircleChartedSpace (2 * Real.pi) positive_radian_period
      ContMDiffAt 𝓘(ℝ,Fin 2 → ℝ) 𝓘(ℝ,ℝ) ∞ (phase A B) y) :
    letI := actualAddCircleChartedSpace (2 * Real.pi) positive_radian_period
    let C := AddCircle (2 * Real.pi)
    let f : C × (Fin 2 → ℝ) → C × (Fin 2 → ℝ) :=
      fun z ↦ (z.1 - phase A B z.2, B.chart (A.chart.symm z.2))
    ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 2 → ℝ)) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 2 → ℝ)) ∞ f (h,y) ∧
      ∀ᶠ z : C × (Fin 2 → ℝ) in 𝓝 (h,y),
        z.2 ∈ (A.chart.symm.trans B.chart).source ∧
        z.2 ∈ A.domain ∧ B.chart (A.chart.symm z.2) ∈ B.domain ∧
        (Multiplicative.ofAdd (f z).1 : Multiplicative (AddCircle P)) • B.representative (f z).2 =
          (Multiplicative.ofAdd z.1 : Multiplicative (AddCircle P)) • A.representative z.2 := by
  letI := actualAddCircleChartedSpace (2 * Real.pi) positive_radian_period
  obtain ⟨hs,hq⟩ := actual_bundle_switch_joint_smooth A B positive_radian_period h y hAB hBase hPhase
  refine ⟨hs,?_⟩
  filter_upwards [hq] with z hz
  exact ⟨hz.1.1,hz.1.2.1,hz.1.2.2,hz.2⟩

#print axioms literal_radian_actual_full_transition
end CannasHarness.Ch23CircleBundleProductTransitionRAW
