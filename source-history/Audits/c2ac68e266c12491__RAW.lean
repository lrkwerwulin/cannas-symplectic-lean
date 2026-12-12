import CannasHarness.Chapter19ActualHW14MinimizingEquivalence

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold Interval
open CannasHarness.Smooth CannasHarness.Smooth.Ch19HW14

section Original
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

private def literalSpeed (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b t : ℝ) : ℝ :=
  Real.sqrt ((G.metric (γ t)).bilinear
    (mfderivWithin IR IE γ (Icc a b) t (1:ℝ)) (mfderivWithin IR IE γ (Icc a b) t (1:ℝ)))

private def literalAction (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (G.metric (γ t)).bilinear
    (mfderivWithin IR IE γ (Icc a b) t (1:ℝ)) (mfderivWithin IR IE γ (Icc a b) t (1:ℝ))

theorem cannas_hw14_action_minimizer_is_length_minimizer_among_smooth_curves
    (G : SmoothRiemannianMetric E M) {a b : ℝ} (hab : a < b) {p q : M} {γ : ℝ → M}
    (ha : γ a = p) (hb : γ b = q) (hs : ContMDiffOn IR IE ∞ γ (Icc a b))
    (hm : ∀ δ : ℝ → M, δ a = p ∧ δ b = q ∧ ContMDiffOn IR IE ∞ δ (Icc a b) →
      literalAction G γ a b ≤ literalAction G δ a b) :
    ∀ δ : ℝ → M, δ a = p ∧ δ b = q ∧ ContMDiffOn IR IE ∞ δ (Icc a b) →
      (∫ t in a..b, literalSpeed G γ a b t) ≤ ∫ t in a..b, literalSpeed G δ a b t :=
  homework14_action_minimum_implies_length_minimum G hab ⟨ha,hb,hs⟩ hm

theorem cannas_hw14_actual_energy_minimum_iff_constant_speed_and_length_minimum
    (G : SmoothRiemannianMetric E M) {a b : ℝ} (hab : a < b) {p q : M} {γ : ℝ → M}
    (ha : γ a = p) (hb : γ b = q) (hs : ContMDiffOn IR IE ∞ γ (Icc a b)) :
    (∀ δ : ℝ → M, δ a = p ∧ δ b = q ∧ ContMDiffOn IR IE ∞ δ (Icc a b) →
      literalAction G γ a b ≤ literalAction G δ a b) ↔
      (∃ k : ℝ, ∀ t ∈ Icc a b, literalSpeed G γ a b t = k) ∧
      (∀ δ : ℝ → M, δ a = p ∧ δ b = q ∧ ContMDiffOn IR IE ∞ δ (Icc a b) →
        (∫ t in a..b, literalSpeed G γ a b t) ≤ ∫ t in a..b, literalSpeed G δ a b t) :=
  homework14_action_minimum_iff_speed_and_length G hab ⟨ha,hb,hs⟩

end Original

#print axioms cannas_hw14_action_minimizer_is_length_minimizer_among_smooth_curves
#print axioms cannas_hw14_actual_energy_minimum_iff_constant_speed_and_length_minimum
