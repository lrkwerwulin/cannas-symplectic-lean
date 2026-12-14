import CannasHarness.Chapter19ActualKeplerRungeLenzConservation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped InnerProductSpace
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerAngularMomentum CannasHarness.Chapter19ActualKeplerRungeLenz

theorem raw_Ch19_actual_phase_Runge_Lenz_with_book_sign {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (h₀ : t₀ ∈ s) :
    angularMomentum (p t) (angularMomentum (q t) (p t)) + ((m*κ)/‖q t‖) • q t =
    angularMomentum (p t₀) (angularMomentum (q t₀) (p t₀)) + ((m*κ)/‖q t₀‖) • q t₀ :=
  actualRungeLenz_constant h hs hc ht h₀

theorem raw_Ch19_actual_fixed_initial_focus_on_given_trajectory {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (h₀ : t₀ ∈ s) :
    ‖q t‖ + ⟪(-(m*κ))⁻¹ • (angularMomentum (p t₀) (angularMomentum (q t₀) (p t₀))
      + ((m*κ)/‖q t₀‖) • q t₀), q t⟫_ℝ =
      ‖angularMomentum (q t₀) (p t₀)‖^2/(-(m*κ)) :=
  actualKeplerFocus_relation h hκ hs hc ht h₀

theorem raw_Ch19_actual_eccentricity_and_signed_Hamiltonian {m κ : ℝ}
    (hm : m ≠ 0) (hκ : κ ≠ 0) {q : Position} (hq : q ≠ 0) (p : Position) :
    ‖(-(m*κ))⁻¹ • (angularMomentum p (angularMomentum q p) + ((m*κ)/‖q‖) • q)‖^2 =
      1 + 2*m*(‖p‖^2/(2*m)+κ/‖q‖)*‖angularMomentum q p‖^2/(m*κ)^2 :=
  actualKeplerEccentricity_sq hm hκ hq p

#print axioms raw_Ch19_actual_phase_Runge_Lenz_with_book_sign
#print axioms raw_Ch19_actual_fixed_initial_focus_on_given_trajectory
#print axioms raw_Ch19_actual_eccentricity_and_signed_Hamiltonian
