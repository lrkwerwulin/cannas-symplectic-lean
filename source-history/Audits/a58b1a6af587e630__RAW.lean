import CannasHarness.Chapter20ActualProperExponentialDualValue

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Topology
open scoped ContDiff
open CannasHarness.Legendre.Ch20

theorem raw_exp_legendre_open_domain_actual_covector (a : ℝ) :
    {ξ : ℝ | Tendsto (fun x : ℝ => Real.exp x + a*x - ξ*x) (cocompact ℝ) atTop} = Ioi a ∧
    ∃ e : OpenPartialHomeomorph ℝ ℝ, e.source = univ ∧ e.target = Ioi a ∧
      (∀ x u : ℝ, fderiv ℝ (fun y : ℝ => Real.exp y + a*y) x u = e x * u) ∧
      (∀ ξ ∈ Ioi a, e.symm ξ = Real.log (ξ-a)) ∧
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm (Ioi a) := by
  constructor
  · ext ξ
    have h := Set.ext_iff.mp (bookExponentialStabilityDomain_eq a) ξ
    change ((∀ x, 0 < deriv (deriv (bookExponentialPerturbation a ξ)) x) ∧
      Tendsto (bookExponentialPerturbation a ξ) (cocompact ℝ) atTop) ↔ a < ξ at h
    have hp (x : ℝ) : 0 < deriv (deriv (bookExponentialPerturbation a ξ)) x := by
      rw [bookExponentialPerturbation_second_deriv]
      exact Real.exp_pos x
    rwa [and_iff_right hp] at h
  · refine ⟨bookExponentialLegendreDiffeomorph a,rfl,rfl,?_,fun _ _ => rfl,
      (bookExponentialLegendreDiffeomorph_smooth a).1,
      (bookExponentialLegendreDiffeomorph_smooth a).2⟩
    intro x u
    change fderiv ℝ (bookExponential a) x u = bookExponentialLegendre a x * u
    rw [bookExponential_covector, bookExponentialLegendre_value]

theorem raw_exponential_dual_literal_attained_value_and_action_derivative {a ξ : ℝ} (hξ : a < ξ) :
    (∃! x, IsMinOn (fun y : ℝ => Real.exp y + a*y - ξ*y) univ x) ∧
    IsMinOn (fun y : ℝ => Real.exp y + a*y - ξ*y) univ (Real.log (ξ-a)) ∧
    -sInf (Set.range (fun x : ℝ => Real.exp x + a*x - ξ*x)) =
      (ξ-a)*Real.log (ξ-a)-(ξ-a) ∧
    HasDerivAt (fun ℓ : ℝ => -sInf (Set.range (fun x : ℝ => Real.exp x + a*x - ℓ*x)))
      (Real.log (ξ-a)) ξ := by
  have hmin := bookExponentialPerturbation_unique_min hξ
  exact ⟨⟨_, hmin.1, hmin.2⟩, hmin.1, bookExponentialDual_value hξ,
    bookExponentialDual_hasDerivAt hξ⟩

theorem raw_exponential_dual_boundary_has_no_attained_minimum (a : ℝ) :
    sInf (Set.range (fun x : ℝ => Real.exp x+a*x-a*x)) = 0 ∧
    (¬ ∃ x, IsMinOn (fun y : ℝ => Real.exp y+a*y-a*y) univ x) ∧
    ∀ ξ < a, ¬ BddBelow (Set.range (fun x : ℝ => Real.exp x+a*x-ξ*x)) :=
  ⟨(bookExponentialPerturbation_boundary_unattained a).1,
    (bookExponentialPerturbation_boundary_unattained a).2,
    fun _ h => bookExponentialPerturbation_below_domain_no_lower_bound h⟩

#print axioms raw_exp_legendre_open_domain_actual_covector
#print axioms raw_exponential_dual_literal_attained_value_and_action_derivative
#print axioms raw_exponential_dual_boundary_has_no_attained_minimum
