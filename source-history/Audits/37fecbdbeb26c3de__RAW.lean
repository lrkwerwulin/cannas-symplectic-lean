import CannasHarness.Chapter19ActualHW14ConstantSpeed

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped Interval ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch19HW14

section Original
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

private def literalLength (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt ((G.metric (γ t)).bilinear
    (mfderivWithin IR IE γ (Icc a b) t (1:ℝ)) (mfderivWithin IR IE γ (Icc a b) t (1:ℝ)))

theorem cannas_hw14_arc_length_same_under_time_change (G : SmoothRiemannianMetric E M)
    {γ : ℝ → M} {τ : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hγ : ContMDiffOn IR IE ∞ γ (Icc a b)) (hτ : ContDiffOn ℝ ∞ τ (Icc c d))
    (hm : MonotoneOn τ (Icc c d)) (ha : τ c = a) (hb : τ d = b) :
    literalLength G (γ ∘ τ) c d = literalLength G γ a b :=
  homework14_arclength_increasing G hab hcd hγ (hτ.of_le (by simp)) hm ha hb

theorem cannas_hw14_arc_length_same_under_reversed_time (G : SmoothRiemannianMetric E M)
    {γ : ℝ → M} {τ : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hγ : ContMDiffOn IR IE ∞ γ (Icc a b)) (hτ : ContDiffOn ℝ ∞ τ (Icc c d))
    (hm : AntitoneOn τ (Icc c d)) (hb : τ c = b) (ha : τ d = a) :
    literalLength G (γ ∘ τ) c d = literalLength G γ a b :=
  homework14_arclength_decreasing G hab hcd hγ (hτ.of_le (by simp)) hm hb ha

theorem cannas_hw14_regular_curve_has_constant_speed_reparametrization
    (G : SmoothRiemannianMetric E M) {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn IR IE ∞ γ (Icc a b))
    (hreg : ∀ t ∈ Icc a b, mfderivWithin IR IE γ (Icc a b) t (1:ℝ) ≠ 0) :
    ∃ τ : ℝ → ℝ, ContDiffOn ℝ ∞ τ (Icc a b) ∧ StrictMonoOn τ (Icc a b) ∧
      MapsTo τ (Icc a b) (Icc a b) ∧ τ a = a ∧ τ b = b ∧
      ContMDiffOn IR IE ∞ (γ ∘ τ) (Icc a b) ∧
      literalLength G (γ ∘ τ) a b = literalLength G γ a b ∧
      ∀ t ∈ Icc a b,
        Real.sqrt ((G.metric (γ (τ t))).bilinear
          (mfderivWithin IR IE (γ ∘ τ) (Icc a b) t (1:ℝ))
          (mfderivWithin IR IE (γ ∘ τ) (Icc a b) t (1:ℝ))) =
        literalLength G γ a b / (b-a) :=
  homework14_constant_speed_reparam G hab hγ hreg

end Original

#print axioms cannas_hw14_arc_length_same_under_time_change
#print axioms cannas_hw14_arc_length_same_under_reversed_time
#print axioms cannas_hw14_regular_curve_has_constant_speed_reparametrization
