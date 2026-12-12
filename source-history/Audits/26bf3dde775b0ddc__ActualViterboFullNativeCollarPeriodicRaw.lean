import CannasHarness.Chapter11ViterboActualTranslatedCollarPeriodic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped ContDiff
open CannasHarness.Smooth
open Ch11ViterboActualTranslatedCollarPeriodic Ch11ViterboActualBoundedCollarPeriodic
open Ch11ViterboActualQuadraticTailGradient

theorem auditActualBoundedCollarPositiveSmoothPeriodicOrbit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (g : E→ℝ) (hg : ContDiff ℝ ∞ g) (hRange : ∀x,g x∈Icc (0:ℝ) 1)
    (R : ℝ) (hR : 0≤R) (hOut : EqOn g (fun _=>1) ((closedBall (0:E) R)ᶜ))
    (hZero : ∃z,g=ᶠ[𝓝 z] fun _=>0) :
    ∃ P : ℝ,∃ γ : ℝ→E,0<P ∧ ContDiff ℝ ∞ γ ∧ Periodic γ P ∧
      (∀t,g (γ t)∈Ioo (0:ℝ) 1) ∧
      (∀t,HasDerivAt γ (J (actualViterboCompactGradient g (γ t))) t) ∧ ∃t,γ t≠γ 0 :=
  actual_viterbo_native_collar_orbit_without_centered_lower_plateau J hJ hJi
    g hg hRange R hR hOut hZero

#print axioms auditActualBoundedCollarPositiveSmoothPeriodicOrbit
#print axioms actual_viterbo_native_transition_collar_has_periodic_hamiltonian_orbit

