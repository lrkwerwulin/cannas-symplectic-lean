import CannasHarness.Chapter19OriginalShortEulerLagrangeMinimum
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Ch19OriginalMinimumRaw
open Variation Variation.Ch19ActualFirstVariation Variation.Ch19CompactPositiveHessianTube
open Variation.Ch19OriginalLegendreUniformConstants Variation.Ch19OriginalShortEulerLagrangeMinimum Variation.Ch19UniformHessianLocalMinimum
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem raw01_LITERAL_original19_3 [FiniteDimensional ℝ A]
    (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) : shortEulerLagrangeMinimizesStatement U F γ a b :=
  shortEulerLagrangeMinimizes U F γ a b

theorem raw02_no_uniform_Hessian_or_minimum_premise [FiniteDimensional ℝ A]
    (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hpos : ∀ x ∈ U, Legendre.HessianPositive (fun v : A => F (x, v)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → d - c < ε → IsLocallyMinimizing U F γ c d :=
  shortEulerLagrangeMinimizes U F γ a b hU hF hpos hγ hEL

theorem raw03_actual_ALL_C1_competitors_and_ONE_time_bound [FiniteDimensional ℝ A]
    (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hpos : ∀ x ∈ U, Legendre.HessianPositive (fun v : A => F (x, v)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → d - c < ε →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ → A, IsAdmissible U η c d (γ c) (γ d) →
        (∀ t ∈ Icc c d, ‖η t - γ t‖ < ρ ∧ ‖derivWithin η (Icc c d) t - derivWithin γ (Icc c d) t‖ < ρ) →
        action F γ c d ≤ action F η c d :=
  raw02_no_uniform_Hessian_or_minimum_premise U F γ a b hU hF hpos hγ hEL

theorem raw04_degenerate_outer_interval_not_an_extra_hypothesis [FiniteDimensional ℝ A]
    (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a : ℝ) : shortEulerLagrangeMinimizesStatement U F γ a a :=
  shortEulerLagrangeMinimizes U F γ a a

theorem raw05_ZERO_DIMENSION_literal_original
    (U : Set (Fin 0 → ℝ)) (F : (Fin 0 → ℝ) × (Fin 0 → ℝ) → ℝ) (γ : ℝ → (Fin 0 → ℝ)) (a b : ℝ) :
    shortEulerLagrangeMinimizesStatement U F γ a b := shortEulerLagrangeMinimizes U F γ a b

theorem raw06_REAL_LINE_literal_original (U : Set ℝ) (F : ℝ × ℝ → ℝ) (γ : ℝ → ℝ) (a b : ℝ) :
    shortEulerLagrangeMinimizesStatement U F γ a b := shortEulerLagrangeMinimizes U F γ a b

theorem raw07_uniform_constants_DERIVED_from_original_pointwise [FiniteDimensional ℝ A]
    (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hpos : ∀ x ∈ U, Legendre.HessianPositive (fun v : A => F (x, v))) (hγ : IsAdmissible U γ a b (γ a) (γ b)) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 ≤ C ∧ UniformPhaseHessianLower F γ a b δ m C :=
  original_legendre_constructs_uniform_constants U F γ a b hab hU hF hpos hγ

theorem raw08_ACTUAL_velocity_Hessian_dictionary (U : Set A) (F : A × A → ℝ)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A))) (x v u : A) (hx : x ∈ U) :
    Legendre.hessianQuadratic (fun w : A => F (x, w)) v u = (fderiv ℝ (fderiv ℝ F) (x, v) (0, u)) (0, u) :=
  original_velocity_hessian_eq_full U F hU hF x v u hx

theorem raw09_ACTUAL_compact_pointwise_to_tube [FiniteDimensional ℝ A]
    (K : Set (A × A)) (hK : IsCompact K) (H : (A × A) → HessianOperator (A := A))
    (hc : ∀ x ∈ K, ContinuousAt H x) (hp : ∀ z ∈ K, ∀ v : A, v ≠ 0 → 0 < H z (0, v) (0, v)) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 ≤ C ∧ ∀ x ∈ K, ∀ z ∈ Metric.ball x δ, ∀ u v : A,
      m * ‖v‖ ^ 2 - C * ‖u‖ ^ 2 ≤ H z (u, v) (u, v) := compact_positive_velocity_uniform_tube K hK H hc hp

theorem raw10_TRUE_EL_restriction (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b c d : ℝ)
    (hab : a < b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b) : EulerLagrangeOn F γ c d :=
  eulerLagrangeOn_restrict U F γ a b c d hab hac hcd hdb hU hF hγ hEL

theorem raw11_closed_endpoint_native_velocities (f : ℝ → A) (a b c d : ℝ)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    EqOn (derivWithin f (Icc c d)) (derivWithin f (Icc a b)) (Icc c d) := derivWithin_eqOn_subinterval f a b c d hac hcd hdb hf

theorem raw12_empty_unit_sphere_no_hidden_Nontrivial
    (K : Set ((Fin 0 → ℝ) × (Fin 0 → ℝ))) (hK : IsCompact K) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 ≤ C ∧ ∀ x ∈ K, ∀ z ∈ Metric.ball x δ, ∀ u v : Fin 0 → ℝ,
      m * ‖v‖ ^ 2 - C * ‖u‖ ^ 2 ≤ (0 : HessianOperator (A := Fin 0 → ℝ)) (u, v) (u, v) := by
  apply compact_positive_velocity_uniform_tube K hK (fun _ => 0)
  · intro x _hx
    exact continuousAt_const
  · intro z _hz v hv
    exact False.elim (hv (Subsingleton.elim _ _))

#print axioms raw01_LITERAL_original19_3
#print axioms raw02_no_uniform_Hessian_or_minimum_premise
#print axioms raw03_actual_ALL_C1_competitors_and_ONE_time_bound
#print axioms raw04_degenerate_outer_interval_not_an_extra_hypothesis
#print axioms raw05_ZERO_DIMENSION_literal_original
#print axioms raw06_REAL_LINE_literal_original
#print axioms raw07_uniform_constants_DERIVED_from_original_pointwise
#print axioms raw08_ACTUAL_velocity_Hessian_dictionary
#print axioms raw09_ACTUAL_compact_pointwise_to_tube
#print axioms raw10_TRUE_EL_restriction
#print axioms raw11_closed_endpoint_native_velocities
#print axioms raw12_empty_unit_sphere_no_hidden_Nontrivial
end CannasHarness.Ch19OriginalMinimumRaw
