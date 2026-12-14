import CannasHarness.Chapter19ActualAffineVelocityFirstIntegral

set_option autoImplicit false
set_option warningAsError true
open Set Module
open scoped ContDiff Matrix
open CannasHarness.Smooth.Ch19AffineVelocityFirstIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Raw check with the author's actual scalar partial derivatives, not
an arbitrary assumed velocity kernel or an assumed first integral. -/
theorem raw_actual_printed_rows_preserve_F0 {n : ℕ}
    (b₀ : Basis (Fin n) ℝ E) {U : Set E} {F₀ : E → ℝ} {F : Fin n → E → ℝ}
    {γ : ℝ → E} {a b : ℝ} (hU : IsOpen U) (hF₀ : DifferentiableOn ℝ F₀ U)
    (hc : ContinuousOn γ (Icc a b)) (hUγ : MapsTo γ (Icc a b) U)
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hrows : ∀ t ∈ Ioo a b, ∀ i : Fin n,
      fderiv ℝ F₀ (γ t) (b₀ i) = ∑ j : Fin n,
        (fderiv ℝ (F i) (γ t) (b₀ j) - fderiv ℝ (F j) (γ t) (b₀ i)) *
          b₀.repr (deriv γ t) j) :
    ∀ t ∈ Icc a b, F₀ (γ t) = F₀ (γ a) :=
  original_affine_first_integral_on_interval (A := F) b₀ hU hF₀ hc hUγ hd hrows

theorem raw_actual_distinct_F0_endpoints_no_solution {n : ℕ}
    (b₀ : Basis (Fin n) ℝ E) {U : Set E} {F₀ : E → ℝ} {F : Fin n → E → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U) (hF₀ : DifferentiableOn ℝ F₀ U)
    {p q : E} (hne : F₀ p ≠ F₀ q) :
    ¬∃ γ : ℝ → E, γ a = p ∧ γ b = q ∧ ContinuousOn γ (Icc a b) ∧
      MapsTo γ (Icc a b) U ∧ (∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t) ∧
      ∀ t ∈ Ioo a b, ∀ i : Fin n, fderiv ℝ F₀ (γ t) (b₀ i) =
        ∑ j : Fin n, (fderiv ℝ (F i) (γ t) (b₀ j) -
          fderiv ℝ (F j) (γ t) (b₀ i)) * b₀.repr (deriv γ t) j :=
  original_affine_distinct_level_endpoints_impossible (A := F) b₀ hab hU hF₀ hne

theorem raw_printed_odd_matrix_is_singular {n : ℕ} (b₀ : Basis (Fin n) ℝ E)
    (F : Fin n → E → ℝ) (x : E) (hodd : Odd n) :
    Matrix.det (Matrix.of (fun i j : Fin n => fderiv ℝ (F i) x (b₀ j) -
      fderiv ℝ (F j) x (b₀ i))) = 0 := by
  exact velocitySkew_odd_det_eq_zero b₀ F x (by simpa only [Fintype.card_fin] using hodd)

theorem raw_linear_in_velocity_with_true_EL_connects_arbitrary_endpoints
    {a b : ℝ} (hab : a < b) (p q : ℝ) :
    (∀ x v : ℝ, deriv (fun w => (fun _z w : ℝ => w) x w) v = 1) ∧
    (∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ γ a = p ∧ γ b = q ∧ ∀ t : ℝ,
      HasDerivAt (fun s => deriv (fun w => (fun _z w : ℝ => w) (γ s) w) (deriv γ s))
        (deriv (fun x => (fun _z w : ℝ => w) x (deriv γ t)) (γ t)) t) :=
  ⟨pureVelocityLagrangian_momentum, affine_degenerate_actual_all_endpoints hab p q⟩

#print axioms raw_actual_printed_rows_preserve_F0
#print axioms raw_actual_distinct_F0_endpoints_no_solution
#print axioms raw_printed_odd_matrix_is_singular
#print axioms raw_linear_in_velocity_with_true_EL_connects_arbitrary_endpoints
