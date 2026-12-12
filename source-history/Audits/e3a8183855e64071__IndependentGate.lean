import CannasHarness.Chapter19UniformHessianLocalMinimum
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Ch19UniformCriterionRaw
open Variation Variation.Ch19ActualFirstVariation Variation.Ch19EulerLagrangeLinearCancellation Variation.Ch19UniformHessianLocalMinimum
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem raw01_EL_converse_stationarity_NOT_minimum (U : Set A) (F : A × A → ℝ) (γ u : ℝ → A) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hu : IsEndpointVariationField u a b) (hEL : EulerLagrangeOn F γ a b) :
    HasDerivAt (fun ε => action F (endpointVariation γ u ε) a b) 0 0 :=
  eulerLagrange_actual_stationarity U F γ u a b hab hU hF hγ hu hEL

theorem raw02_actual_linear_integral_cancellation (U : Set A) (F : A × A → ℝ) (γ u : ℝ → A) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hu : IsEndpointVariationField u a b) (hEL : EulerLagrangeOn F γ a b) :
    (∫ t in a..b, fderiv ℝ F (phase γ a b t) (phase u a b t)) = 0 :=
  eulerLagrange_linear_phase_integral_zero U F γ u a b hab hU hF hγ hu hEL

variable [CompleteSpace A]

theorem raw03_TRUE_Hessian_to_original_C1_minimum (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b δ m C : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b)
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hH : UniformPhaseHessianLower F γ a b δ m C)
    (hshort : C * (b - a) ^ 2 ≤ m) : IsLocallyMinimizing U F γ a b :=
  uniform_native_hessian_local_minimum U F γ a b δ m C hab hU hF hγ hEL hδ hm hC hH hshort

theorem raw04_actual_quantified_competitors (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b δ m C : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b)
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hH : UniformPhaseHessianLower F γ a b δ m C)
    (hshort : C * (b - a) ^ 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ → A, IsAdmissible U η a b (γ a) (γ b) →
      (∀ t ∈ Icc a b, ‖η t - γ t‖ < ε ∧ ‖derivWithin η (Icc a b) t - derivWithin γ (Icc a b) t‖ < ε) →
      action F γ a b ≤ action F η a b :=
  raw03_TRUE_Hessian_to_original_C1_minimum U F γ a b δ m C hab hU hF hγ hEL hδ hm hC hH hshort

theorem raw05_not_restricted_to_finite_dimension (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b δ m C : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b)
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C)
    (hNative : ∀ t ∈ Icc a b, ∀ z ∈ Metric.ball (phase γ a b t) δ, ∀ u v : A,
      m * ‖v‖ ^ 2 - C * ‖u‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ F) z (u, v)) (u, v))
    (hshort : C * (b - a) ^ 2 ≤ m) : IsLocallyMinimizing U F γ a b :=
  raw03_TRUE_Hessian_to_original_C1_minimum U F γ a b δ m C hab hU hF hγ hEL hδ hm hC hNative hshort

theorem raw06_pure_velocity_coercive_case (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b δ m : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b)
    (hδ : 0 < δ) (hm : 0 < m) (hH : UniformPhaseHessianLower F γ a b δ m 0) :
    IsLocallyMinimizing U F γ a b :=
  raw03_TRUE_Hessian_to_original_C1_minimum U F γ a b δ m 0 hab hU hF hγ hEL hδ hm le_rfl hH (by simp; exact hm.le)

theorem raw07_actual_real_line_criterion (U : Set ℝ) (F : ℝ × ℝ → ℝ) (γ : ℝ → ℝ) (a b δ m C : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b)
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hH : UniformPhaseHessianLower F γ a b δ m C)
    (hshort : C * (b - a) ^ 2 ≤ m) : IsLocallyMinimizing U F γ a b :=
  uniform_native_hessian_local_minimum U F γ a b δ m C hab hU hF hγ hEL hδ hm hC hH hshort

theorem raw08_zero_dimensional_without_hidden_Nontrivial
    (U : Set (Fin 0 → ℝ)) (F : (Fin 0 → ℝ) × (Fin 0 → ℝ) → ℝ) (γ : ℝ → (Fin 0 → ℝ)) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set (Fin 0 → ℝ))))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b) : IsLocallyMinimizing U F γ a b := by
  have hH : UniformPhaseHessianLower F γ a b 1 1 0 := by
    intro t _ht z _hz u v
    have hu : u = 0 := Subsingleton.elim _ _
    have hv : v = 0 := Subsingleton.elim _ _
    have hl : 1 * ‖v‖ ^ 2 - 0 * ‖u‖ ^ 2 = 0 := by
      rw [hv, norm_zero]
      ring
    have hp : (u, v) = (0 : (Fin 0 → ℝ) × (Fin 0 → ℝ)) := Prod.ext hu hv
    simp only [hl, hp, map_zero, le_refl]
  exact uniform_native_hessian_local_minimum U F γ a b 1 1 0 hab hU hF hγ hEL zero_lt_one zero_lt_one le_rfl hH (by simp)

#print axioms raw01_EL_converse_stationarity_NOT_minimum
#print axioms raw02_actual_linear_integral_cancellation
#print axioms raw03_TRUE_Hessian_to_original_C1_minimum
#print axioms raw04_actual_quantified_competitors
#print axioms raw05_not_restricted_to_finite_dimension
#print axioms raw06_pure_velocity_coercive_case
#print axioms raw07_actual_real_line_criterion
#print axioms raw08_zero_dimensional_without_hidden_Nontrivial
end CannasHarness.Ch19UniformCriterionRaw
