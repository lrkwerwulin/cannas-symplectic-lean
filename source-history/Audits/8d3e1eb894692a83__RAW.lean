import CannasHarness.Chapter20ActualPrintedAffineQuadraticStability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter
open scoped Topology ContDiff
open CannasHarness.Smooth.HW15Scalar

theorem raw_Ch20_1_actual_printed_Cinf_quadratic_derivatives (a p u : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => x^2+a*x) ∧
      fderiv ℝ (fun x : ℝ => x^2+a*x) p u = (2*p+a)*u ∧
      deriv (deriv (fun t : ℝ => (p+t*u)^2+a*(p+t*u))) 0 = 2*u^2 :=
  ⟨printedAffineQuadratic_contDiff a,printedAffineQuadratic_fderiv a p u,
    printedAffineQuadratic_directional_second_deriv a p u 0⟩

theorem raw_Ch20_1_actual_scalar_quadratic_minimum (a : ℝ) :
    (∀ x : ℝ, deriv (fun y : ℝ => y^2+a*y) x = 0 ↔ x=-(a/2)) ∧
    (∀ x : ℝ, IsLocalMin (fun y : ℝ => y^2+a*y) x ↔ x=-(a/2)) ∧
    (∀ x : ℝ, IsMinOn (fun y : ℝ => y^2+a*y) univ x ↔ x=-(a/2)) ∧
      (-(a/2))^2+a*(-(a/2))=-(a^2/4) :=
  ⟨printedAffineQuadratic_critical_iff a,printedAffineQuadratic_local_min_iff a,
    (printedAffineQuadratic_unique_min a).1,(printedAffineQuadratic_unique_min a).2⟩

theorem raw_Ch20_1_actual_scalar_quadratic_coercivity (a : ℝ) :
    Tendsto (fun x : ℝ => x^2+a*x) (cocompact ℝ) atTop ∧
    Tendsto (fun x : ℝ => x^2+a*x) atBot atTop ∧
    Tendsto (fun x : ℝ => x^2+a*x) atTop atTop := by
  have h := printedAffineQuadratic_tendsto_cocompact a
  have hh := h
  rw [cocompact_eq_atBot_atTop,tendsto_sup] at hh
  exact ⟨h,hh⟩

#print axioms raw_Ch20_1_actual_printed_Cinf_quadratic_derivatives
#print axioms raw_Ch20_1_actual_scalar_quadratic_minimum
#print axioms raw_Ch20_1_actual_scalar_quadratic_coercivity
