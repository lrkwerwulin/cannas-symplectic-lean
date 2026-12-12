import CannasHarness.Chapter11ViterboActualBoundedCollarPeriodic

/-! Remove the artificial choice of an origin in the lower
plateau. An actual local zero patch suffices: translate the collar
height, run the bounded collar theorem, and translate its real
Hamiltonian orbit back with the same positive period. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 460000
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualTranslatedCollarPeriodic
open Ch11ViterboActualBoundedCollarPeriodic Ch11ViterboActualQuadraticTailGradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem actual_viterbo_native_collar_orbit_without_centered_lower_plateau
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (g : E→ℝ) (hg : ContDiff ℝ ∞ g) (hRange : ∀x,g x∈Icc (0:ℝ) 1)
    (R : ℝ) (hR : 0≤R) (hOut : EqOn g (fun _=>1) ((closedBall (0:E) R)ᶜ))
    (hZero : ∃ z,g=ᶠ[𝓝 z] fun _=>0) :
    ∃ P : ℝ,∃ γ : ℝ→E,0<P ∧ ContDiff ℝ ∞ γ ∧ Periodic γ P ∧
      (∀t,g (γ t)∈Ioo (0:ℝ) 1) ∧
      (∀t,HasDerivAt γ (J (actualViterboCompactGradient g (γ t))) t) ∧
      ∃t,γ t≠γ 0 := by
  obtain ⟨z,hz⟩ := hZero
  let f : E→ℝ := fun x=>g (x+z)
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_id.add contDiff_const)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hz
  have hFlat (x : E) (hx : ‖x‖≤r/2) : f x=0 := by
    apply hball
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact hx.trans_lt (half_lt_self hr)
  let D := R+‖z‖+1
  have hD : 0<D := add_pos_of_nonneg_of_pos (add_nonneg hR (norm_nonneg _)) zero_lt_one
  let B := D^2
  have hB : 0<B := sq_pos_of_pos hD
  have hOutF (x : E) (hx : B<‖x‖^2) : f x=1 := by
    have hw : D<‖x‖ := (sq_lt_sq₀ hD.le (norm_nonneg _)).mp hx
    have htri : ‖x‖≤‖x+z‖+‖z‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x+z) z
    apply hOut
    change ¬ (x+z)∈closedBall (0:E) R
    rw [mem_closedBall,dist_zero_right,not_le]
    change R+‖z‖+1<‖x‖ at hw
    linarith only [hw,htri]
  have hgrad (x : E) : actualViterboCompactGradient f x=actualViterboCompactGradient g (x+z) := by
    have hder := (actual_viterbo_compact_gradient_hasFDerivAt g hg (x+z)).comp x
      ((hasFDerivAt_id x).add_const z)
    change HasFDerivAt f
      ((innerSL ℝ (actualViterboCompactGradient g (x+z))).comp (ContinuousLinearMap.id ℝ E)) x at hder
    rw [ContinuousLinearMap.comp_id] at hder
    apply (InnerProductSpace.toDual ℝ E).injective
    exact (actual_viterbo_compact_gradient_hasFDerivAt f hf x).unique hder
  obtain ⟨P,η,hP,hη,hPer,hBand,hDer,t,ht⟩ :=
    actual_viterbo_native_transition_collar_has_periodic_hamiltonian_orbit J hJ hJi f hf
      (fun x=>hRange (x+z)) B hB hOutF (r/2) (half_pos hr) hFlat
  let γ : ℝ→E := fun t=>η t+z
  refine ⟨P,γ,hP,hη.add contDiff_const,?_,hBand,?_,t,?_⟩
  · intro s
    change η (s+P)+z=η s+z
    rw [hPer s]
  · intro s
    have h := (hDer s).add_const z
    rwa [hgrad (η s)] at h
  · exact fun h=>ht (add_right_cancel h)

#print axioms actual_viterbo_native_collar_orbit_without_centered_lower_plateau
end CannasHarness.Smooth.Ch11ViterboActualTranslatedCollarPeriodic

