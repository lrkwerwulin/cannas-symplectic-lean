import CannasHarness.Chapter19ActualHW14EnergyClock

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Bundle
open scoped Interval ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch19HW14

theorem cannas_hw14_printed_clock_square {a b : ℝ} {τ : ℝ → ℝ}
    (hab : a < b) (h : ContDiff ℝ 1 τ) (_hmono : MonotoneOn τ (Icc a b))
    (ha : τ a = a) (hb : τ b = b) :
    b-a ≤ (∫ t in a..b, deriv τ t ^ 2) ∧
      ((∫ t in a..b, deriv τ t ^ 2) = b-a ↔
        ∀ t ∈ Icc a b, deriv τ t = 1) := by
  have hd : Differentiable ℝ τ := h.differentiable (by decide)
  have hc : Continuous (deriv τ) := h.continuous_deriv (by decide)
  exact homework14_clock_square hab h.continuous.continuousOn
    (fun t _ => (hd t).hasDerivAt.hasDerivWithinAt) hc.continuousOn ha hb

theorem cannas_hw14_real_path_action {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (G : SmoothRiemannianMetric E M) {a b c : ℝ} {γ : ℝ → M} {τ : ℝ → ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ (Icc a b))
    (hc : ∀ t ∈ Icc a b, bookSpeed G γ a b t = c)
    (hτ : ContDiffOn ℝ ∞ τ (Icc a b)) (_hmono : MonotoneOn τ (Icc a b))
    (hmap : MapsTo τ (Icc a b) (Icc a b)) (ha : τ a = a) (hb : τ b = b) :
    bookAction G γ a b ≤ bookAction G (γ ∘ τ) a b ∧
      (bookAction G (γ ∘ τ) a b = bookAction G γ a b ↔
        c = 0 ∨ EqOn τ id (Icc a b)) := by
  have hsq : EqOn (bookSpeedSquared G γ a b) (fun _ => c^2) (Icc a b) := by
    intro t ht
    calc
      bookSpeedSquared G γ a b t = bookSpeed G γ a b t ^ 2 := (bookSpeed_sq G γ a b t).symm
      _ = c^2 := congrArg (fun r : ℝ => r^2) (hc t ht)
  have hzero : c^2 = 0 ↔ c = 0 := by
    constructor <;> intro h <;> nlinarith
  simpa only [hzero] using homework14_action_reparam_constant G hab
    (hγ.mdifferentiableOn (by simp)) hsq (hτ.of_le (by simp)) hmap ha hb

private def actualEuclideanMetric : SmoothRiemannianMetric ℝ ℝ where
  metric := fun _ =>
    { bilinear := LinearMap.mul ℝ ℝ
      symmetric := fun u v => mul_comm (show ℝ from u) (show ℝ from v)
      positive := fun u hu => mul_self_pos.mpr hu }
  smooth := by
    intro X
    have h := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ,ℝ)).comp X.smooth
    change ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t => (show ℝ from X.atPoint t) * (show ℝ from X.atPoint t))
    exact (h.contDiff.mul h.contDiff).contMDiff

theorem cannas_hw14_false_literal_equality_even_on_real_line :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ StrictMonoOn τ (Icc (0:ℝ) 1) ∧
      MapsTo τ (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ¬ EqOn τ id (Icc (0:ℝ) 1) ∧
      bookAction actualEuclideanMetric ((fun _ : ℝ => (0:ℝ)) ∘ τ) 0 1 =
        bookAction actualEuclideanMetric (fun _ => 0) 0 1 :=
  homework14_stationary_equality_counterexample actualEuclideanMetric 0

#print axioms cannas_hw14_printed_clock_square
#print axioms cannas_hw14_real_path_action
#print axioms cannas_hw14_false_literal_equality_even_on_real_line
