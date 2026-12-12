import CannasHarness.Chapter19ActualHW14PiecewiseMinimum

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

private def literalSpeed (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (u : ℝ) : ℝ :=
  Real.sqrt ((G.metric (γ u)).bilinear
    (mfderivWithin IR IE γ (Icc 0 1) u (1:ℝ)) (mfderivWithin IR IE γ (Icc 0 1) u (1:ℝ)))
private def literalLength (G : SmoothRiemannianMetric E M) (γ : ℝ → M) : ℝ :=
  ∫ u in (0:ℝ)..1, literalSpeed G γ u
private def literalAction (G : SmoothRiemannianMetric E M) (γ : ℝ → M) : ℝ :=
  ∫ u in (0:ℝ)..1, (G.metric (γ u)).bilinear
    (mfderivWithin IR IE γ (Icc 0 1) u (1:ℝ)) (mfderivWithin IR IE γ (Icc 0 1) u (1:ℝ))

private def literalDistance (G : SmoothRiemannianMetric E M) (p q : M) : ℝ :=
  sInf {r : ℝ | ∃ δ : ℝ → M, δ 0 = p ∧ δ 1 = q ∧
    (∃ (n : ℕ) (t : Fin (n+1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∀ i : Fin n, ContMDiffOn IR IE ∞ δ (Icc (t i.castSucc) (t i.succ))) ∧
    r = literalLength G δ}

theorem cannas_hw14_action_minimizer_attains_literal_piecewise_distance
    (G : SmoothRiemannianMetric E M) {p q : M} {γ : ℝ → M}
    (hp : γ 0 = p) (hq : γ 1 = q) (hγ : ContMDiffOn IR IE ∞ γ (Icc 0 1))
    (hm : ∀ δ : ℝ → M, δ 0 = p ∧ δ 1 = q ∧ ContMDiffOn IR IE ∞ δ (Icc 0 1) →
      literalAction G γ ≤ literalAction G δ) :
    literalLength G γ = literalDistance G p q :=
  homework14_action_minimizer_attains_riemannian_distance G zero_lt_one ⟨hp,hq,hγ⟩ hm

theorem cannas_hw14_action_minimum_eq_constant_speed_and_literal_piecewise_distance
    (G : SmoothRiemannianMetric E M) {p q : M} {γ : ℝ → M}
    (hp : γ 0 = p) (hq : γ 1 = q) (hγ : ContMDiffOn IR IE ∞ γ (Icc 0 1)) :
    (∀ δ : ℝ → M, δ 0 = p ∧ δ 1 = q ∧ ContMDiffOn IR IE ∞ δ (Icc 0 1) →
      literalAction G γ ≤ literalAction G δ) ↔
      (∃ s : ℝ, ∀ u ∈ Icc (0:ℝ) 1, literalSpeed G γ u = s) ∧
        literalLength G γ = literalDistance G p q :=
  homework14_action_minimum_iff_constant_speed_and_distance G zero_lt_one ⟨hp,hq,hγ⟩

end Original

#print axioms cannas_hw14_action_minimizer_attains_literal_piecewise_distance
#print axioms cannas_hw14_action_minimum_eq_constant_speed_and_literal_piecewise_distance
