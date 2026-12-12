import CannasHarness.Chapter19RestrictionMinimizesComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Ch19RestrictionMinimizesRaw
open Variation.Ch19 Variation.Ch19ManifoldActionLocality Variation.Ch19NativeSmoothSurgery
open Variation.Ch19ManifoldSurgeryActionControl Variation.Ch19RestrictionMinimizesComplete
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

-- Literal original historical API: no approximate path, chart or action-continuity supplier.
theorem raw01_literal_original (L : TangentBundle I M → ℝ) : actionRestrictionMinimizesStatement L :=
  actionRestrictionMinimizes L

theorem raw02_actual_minimizer (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L) (a b c d : ℝ) (p q : M) (γ : ℝ → M)
    (hab : a < b) (hmin : IsActionMinimizer L a b p q γ)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    IsActionMinimizer L c d (γ c) (γ d) γ :=
  actionRestrictionMinimizes L hL a b p q γ hab hmin c d hac hcd hdb

theorem raw03_all_original_competitors (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L) (a b c d : ℝ) (p q : M) (γ η : ℝ → M)
    (hab : a < b) (hmin : IsActionMinimizer L a b p q γ)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hη : IsFixedEndpointPath (E := E) c d (γ c) (γ d) η) :
    manifoldAction L γ c d ≤ manifoldAction L η c d :=
  (raw02_actual_minimizer L hL a b c d p q γ hab hmin hac hcd hdb).2 η hη

theorem raw04_original_admissibility (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L) (a b c d : ℝ) (p q : M) (γ : ℝ → M)
    (hab : a < b) (hmin : IsActionMinimizer L a b p q γ)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    IsFixedEndpointPath (E := E) c d (γ c) (γ d) γ :=
  (raw02_actual_minimizer L hL a b c d p q γ hab hmin hac hcd hdb).1

theorem raw05_entire_interval (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L) (a b : ℝ) (p q : M) (γ : ℝ → M)
    (hab : a < b) (hmin : IsActionMinimizer L a b p q γ) :
    IsActionMinimizer L a b (γ a) (γ b) γ :=
  raw02_actual_minimizer L hL a b a b p q γ hab hmin le_rfl hab le_rfl

theorem raw06_left_anchored (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L) (a b d : ℝ) (p q : M) (γ : ℝ → M)
    (hab : a < b) (hmin : IsActionMinimizer L a b p q γ) (had : a < d) (hdb : d ≤ b) :
    IsActionMinimizer L a d (γ a) (γ d) γ :=
  raw02_actual_minimizer L hL a b a d p q γ hab hmin le_rfl had hdb

theorem raw07_right_anchored (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L) (a b c : ℝ) (p q : M) (γ : ℝ → M)
    (hab : a < b) (hmin : IsActionMinimizer L a b p q γ) (hac : a ≤ c) (hcb : c < b) :
    IsActionMinimizer L c b (γ c) (γ b) γ :=
  raw02_actual_minimizer L hL a b c b p q γ hab hmin hac hcb le_rfl

-- Constructed whole-manifold competitor: no single-chart assumption on its middle.
theorem raw08_actual_lossless_limit (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ η : ℝ → M) (a b c d δ : ℝ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hg : ContMDiffOn R I ∞ γ (Icc a b)) (he : ContMDiffOn R I ∞ η (Icc c d))
    (hc : η c = γ c) (hd : η d = γ d) (hδ : 0 < δ) :
    ∃ ζ : ℝ → M, ContMDiffOn R I ∞ ζ (Icc a b) ∧ ζ a = γ a ∧ ζ b = γ b ∧
      EqOn ζ γ (Ioo a c) ∧ EqOn ζ γ (Ioo d b) ∧
      ‖manifoldAction L ζ c d - manifoldAction L η c d‖ < δ :=
  exists_actual_almost_lossless_competitor L hL γ η a b c d δ hac hcd hdb hg he hc hd hδ

theorem raw09_true_smooth_competition (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ η : ℝ → M) (a b c d δ : ℝ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hg : ContMDiffOn R I ∞ γ (Icc a b)) (he : ContMDiffOn R I ∞ η (Icc c d))
    (hc : η c = γ c) (hd : η d = γ d) (hδ : 0 < δ) :
    ∃ ζ ∈ fixedEndpointPaths (E := E) a b (γ a) (γ b),
      ‖manifoldAction L ζ c d - manifoldAction L η c d‖ < δ := by
  obtain ⟨ζ, hs, ha, hb, _hl, _hr, hclose⟩ := raw08_actual_lossless_limit L hL γ η a b c d δ
    hac hcd hdb hg he hc hd hδ
  exact ⟨ζ, ⟨hs, ha, hb⟩, hclose⟩

omit [FiniteDimensional ℝ E] in
-- Original endpoint VALUES suffice: no native equal-velocity or jet input.
theorem raw10_construct_chart_windows (γ η : ℝ → M) (c d : ℝ) (hcd : c < d)
    (hg : ContMDiffOn R I ∞ γ (Icc c d)) (he : ContMDiffOn R I ∞ η (Icc c d))
    (hc : η c = γ c) (hd : η d = γ d) : Nonempty (SurgeryWindows (E := E) γ η c d) :=
  exists_actual_surgery_windows γ η c d hcd hg he hc hd

omit [FiniteDimensional ℝ E] in
theorem raw11_actual_outer_smooth (γ η : ℝ → M) (c d a b ε : ℝ)
    (W : SurgeryWindows (E := E) γ η c d) (hε : 0 < ε) (hsmall : ε < surgeryScale W)
    (hg : ContMDiffOn R I ∞ γ (Icc a b)) (he : ContMDiffOn R I ∞ η (Icc c d)) :
    ContMDiffOn R I ∞ (surgery W ε) (Icc a b) :=
  surgery_smoothOn_outer W ε a b hε hsmall hg he

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem raw12_left_endpoint_germ (γ η : ℝ → M) (c d ε : ℝ)
    (W : SurgeryWindows (E := E) γ η c d) (hε : 0 < ε) : surgery W ε =ᶠ[𝓝 c] γ :=
  surgery_eventually_gamma_at_left W ε hε

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem raw13_right_endpoint_germ (γ η : ℝ → M) (c d ε : ℝ)
    (W : SurgeryWindows (E := E) γ η c d) (hε : 0 < ε) : surgery W ε =ᶠ[𝓝 d] γ :=
  surgery_eventually_gamma_at_right W ε hε

omit [FiniteDimensional ℝ E] in
theorem raw14_true_three_piece_action (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ : ℝ → M) (a b c d : ℝ) (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hg : ContMDiffOn R I ∞ γ (Icc a b)) :
    manifoldAction L γ a b = manifoldAction L γ a c + manifoldAction L γ c d + manifoldAction L γ d b :=
  manifoldAction_three_pieces L hL γ a b c d hab hac hcd hdb hg

omit [FiniteDimensional ℝ E] in
theorem raw15_actual_total_action_surgery (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ ζ : ℝ → M) (a b c d : ℝ) (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hg : ContMDiffOn R I ∞ γ (Icc a b)) (hz : ContMDiffOn R I ∞ ζ (Icc a b))
    (hl : EqOn ζ γ (Ioo a c)) (hr : EqOn ζ γ (Ioo d b)) :
    manifoldAction L ζ a b = manifoldAction L γ a b - manifoldAction L γ c d + manifoldAction L ζ c d :=
  manifoldAction_of_actual_surgery L hL γ ζ a b c d hab hac hcd hdb hg hz hl hr

theorem raw16_derived_actual_density_bound (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ η : ℝ → M) (c d : ℝ) (W : SurgeryWindows (E := E) γ η c d) (hc : η c = γ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < surgeryScale W → ∀ t ∈ Ioo c (c + 2 * ε),
      ‖L (velocityLift (E := E) (surgery W ε) c d t)‖ ≤ C ∧ ‖L (velocityLift (E := E) η c d t)‖ ≤ C :=
  exists_actual_left_density_bound L hL W hc

theorem raw17_derived_quantitative_action (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ η : ℝ → M) (c d : ℝ) (W : SurgeryWindows (E := E) γ η c d)
    (hcd : c < d) (hg : ContMDiffOn R I ∞ γ (Icc c d)) (he : ContMDiffOn R I ∞ η (Icc c d))
    (hc : η c = γ c) (hd : η d = γ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < surgeryScale W →
      ‖manifoldAction L (surgery W ε) c d - manifoldAction L η c d‖ ≤ 4 * C * ε :=
  exists_actual_manifold_surgery_action_rate L hL W hcd hg he hc hd

theorem raw18_actual_action_tendsto (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ η : ℝ → M) (c d : ℝ) (W : SurgeryWindows (E := E) γ η c d)
    (hcd : c < d) (hg : ContMDiffOn R I ∞ γ (Icc c d)) (he : ContMDiffOn R I ∞ η (Icc c d))
    (hc : η c = γ c) (hd : η d = γ d) :
    Tendsto (fun ε : ℝ => manifoldAction L (surgery W ε) c d) (𝓝[>] 0) (𝓝 (manifoldAction L η c d)) :=
  actual_manifold_surgery_action_tendsto L hL W hcd hg he hc hd

-- No positive dimension, manifold compactness, connectedness, or global chart premise.
theorem raw19_zero_dimensional_model
    (L : TangentBundle 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) → ℝ) : actionRestrictionMinimizesStatement L :=
  actionRestrictionMinimizes L

theorem raw20_native_noncompact_line
    (L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) : actionRestrictionMinimizesStatement L :=
  actionRestrictionMinimizes L

#print axioms raw01_literal_original
#print axioms raw02_actual_minimizer
#print axioms raw03_all_original_competitors
#print axioms raw04_original_admissibility
#print axioms raw05_entire_interval
#print axioms raw06_left_anchored
#print axioms raw07_right_anchored
#print axioms raw08_actual_lossless_limit
#print axioms raw09_true_smooth_competition
#print axioms raw10_construct_chart_windows
#print axioms raw11_actual_outer_smooth
#print axioms raw12_left_endpoint_germ
#print axioms raw13_right_endpoint_germ
#print axioms raw14_true_three_piece_action
#print axioms raw15_actual_total_action_surgery
#print axioms raw16_derived_actual_density_bound
#print axioms raw17_derived_quantitative_action
#print axioms raw18_actual_action_tendsto
#print axioms raw19_zero_dimensional_model
#print axioms raw20_native_noncompact_line
end CannasHarness.Ch19RestrictionMinimizesRaw
