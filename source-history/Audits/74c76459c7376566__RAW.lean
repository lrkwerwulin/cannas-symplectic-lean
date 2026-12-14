import CannasHarness.Chapter23ActualCircleBundleRecenteredTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Literal ordinary circle, actual first adapted chart and original
zero level. The two representatives need not be close in the ambient
space. Only the translated representative is required to be close,
and that fact is proved rather than assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology ContDiff Manifold

namespace CannasHarness.Ch23CircleBundleRecenteredTimeRAW
open Ch23CircleLocalTimeLift Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta
  Ch23CircleLocalReducedSmooth Ch23CircleBundleCocycle Ch23CircleBundleRecenteredTime
  Smooth.Chapter23NativeAddCircleAtlas

local notation "P" => (2 * Real.pi)
private theorem positive_radian_period : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos

theorem literal_radian_recenter_distant_sections
    (μ : (Fin 4 → ℝ) → ℝ)
    [MulAction (Multiplicative (AddCircle P)) (Fin 4 → ℝ)]
    [MulAction (Multiplicative (AddCircle P)) {x : Fin 4 → ℝ // μ x = 0}]
    (A B : RestrictedSection P μ) (y₀ : Fin 2 → ℝ) (hy₀ : y₀ ∈ overlap A B)
    (flow : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (s : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (u p : Fin 4 → ℝ) (hp : μ p = 0) (c : AdaptedLocalResult flow s μ u p)
    (hA : A.representative = levelSection μ flow s u p hp c)
    (hAt : A.representative y₀ = (⟨p,hp⟩ : {x : Fin 4 → ℝ // μ x = 0}))
    (s₀ : (Fin 2 → ℝ) → {x : Fin 4 → ℝ // μ x = 0})
    (hs : s 0 = p) (hsc : ContinuousAt s 0)
    (hId : (fun x : Fin 4 → ℝ ↦ flow (0,x)) =ᶠ[𝓝 p] id)
    (hRight : ∀ᶠ y : Fin 2 → ℝ in 𝓝 0,
      q (G := Multiplicative (AddCircle P)) μ (s₀ y) ∈ A.chart.source ∧
      A.chart (q (G := Multiplicative (AddCircle P)) μ (s₀ y)) = y)
    (hAct : (fun z : ℝ × (Fin 2 → ℝ) ↦
      ((Multiplicative.ofAdd (z.1 : AddCircle P)) • s₀ z.2 :
        {x : Fin 4 → ℝ // μ x = 0}).val) =ᶠ[𝓝 0] fun z ↦ flow (z.1,s z.2))
    (hRest : ∀ (g : Multiplicative (AddCircle P)) (x : {x : Fin 4 → ℝ // μ x = 0}),
      (g • x).val = g • x.val)
    (hT : ContDiffAt ℝ ∞ (A.chart.symm.trans B.chart) y₀)
    (hB : ContDiffAt ℝ ∞ (fun z : Fin 2 → ℝ ↦ (B.representative z).val)
      (B.chart (A.chart.symm y₀)))
    (hMove : ContDiffAt ℝ ∞ (fun x : (Fin 4 → ℝ) ↦
      (Multiplicative.ofAdd (phase A B y₀) : Multiplicative (AddCircle P))⁻¹ • x)
      (B.representative (B.chart (A.chart.symm y₀))).val)
    (hFree : ∀ y ∈ overlap A B, ∀ g : Multiplicative (AddCircle P),
      g • A.representative y = A.representative y → g = 1) :
    letI := actualAddCircleChartedSpace (2 * Real.pi) positive_radian_period
    let τ : (Fin 2 → ℝ) → ℝ := fun y ↦
      (Quotient.out (phase A B y₀) : ℝ) +
      (c.c ((Multiplicative.ofAdd (phase A B y₀) : Multiplicative (AddCircle P))⁻¹ •
        (B.representative (B.chart (A.chart.symm y))).val)).1
    ContDiffAt ℝ ∞ τ y₀ ∧
      (∀ᶠ y in 𝓝 y₀, y ∈ overlap A B ∧
        (Multiplicative.ofAdd (τ y : AddCircle (2 * Real.pi))) • A.representative y =
          B.representative (B.chart (A.chart.symm y))) ∧
      ContMDiffAt 𝓘(ℝ,Fin 2 → ℝ) 𝓘(ℝ,ℝ) ∞ (phase A B) y₀ := by
  obtain ⟨V,ho,hi,hv⟩ := exists_actual_time_neighborhood P μ flow s u p hp c
    A.chart s₀ hs hsc hId hRight hAct
  rw [← hA] at hv
  have h₀ : A.representative y₀ ∈ V := hAt.symm ▸ hi
  have hθ : ContDiffAt ℝ ∞ (fun x : Amb ↦ (c.c x).1) (A.representative y₀).val := by
    rw [hAt]
    exact c.smooth_here.fst
  exact actual_recentered_time_and_native_phase A B positive_radian_period (fun x ↦ (c.c x).1) y₀
    hy₀ V ho h₀ hv hRest hθ hT hB hMove hFree

#print axioms literal_radian_recenter_distant_sections
end CannasHarness.Ch23CircleBundleRecenteredTimeRAW
