import CannasHarness.Chapter11ViterboActualContinuousHamiltonianCurve

/-! Exact reciprocal critical-point/ordinary-Hamiltonian-curve correspondence
for given inverse gradient maps. The genuine Fenchel construction is not assumed
proved here; nonconstant solutions require a separate existence argument. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualCriticalHamiltonianCorrespondence
open Ch11ViterboActualNativeDualAction Ch11ViterboActualContinuousHamiltonianCurve
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualFullLpIntegralSymmetry Ch11ViterboActualLpIntegratedODE
open Ch11ViterboActualLpIntegratedUnique
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_viterbo_dual_critical_to_ordinary_hamiltonian (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (G : E→ℝ) (p Q : E→E) (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (hQ : Continuous Q) (hQP : LeftInverse Q p)
    (f : ActualViterboLpForcing E T)
    (hc : fderiv ℝ (actualViterboNativeDualAction J k T hT G) f=0) :
    let x := actualViterboPeriodicInverse J k T f
    ActualViterboHamiltonianCurve (actualViterboShiftedHamiltonianVelocity J k Q) T x ∧
      (f : ℝ→E) =ᵐ[actualViterboPeriodMeasure T] (fun t=>Q (x t)) := by
  let x := actualViterboPeriodicInverse J k T f
  let Z := actualViterboShiftedHamiltonianVelocity J k Q
  have hPx : (fun t=>p (f t)) =ᵐ[actualViterboPeriodMeasure T] x :=
    (actual_viterbo_native_dual_critical_ae_equation J hJ hJi k T hT hn G p hG hL f).mp hc
  have hfQ : (f : ℝ→E) =ᵐ[actualViterboPeriodMeasure T] (fun t=>Q (x t)) := by
    filter_upwards [hPx] with t ht
    rw [←ht,hQP]
  have hx : ActualViterboCyclicIntegralSolution J k T f x :=
    (actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT hn f).1
  refine ⟨⟨hx.1,hx.2.1,?_⟩,hfQ⟩
  apply (actual_viterbo_integral_iff_interior_ode Z
    (actual_viterbo_shifted_hamiltonian_velocity_continuous J k Q hQ) T hT x hx.1).mpr
  intro s t hs hst ht
  rw [hx.2.2 s t hs hst ht]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hst]
  have hfQ' : (f : ℝ→E) =ᵐ[volume.restrict (Ioc s t)] (fun t=>Q (x t)) :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl) hfQ
  filter_upwards [hfQ'] with u hu
  change J (f u)-k•J (x u)=J (Q (x u))-k•J (x u)
  rw [hu]

theorem actual_viterbo_ordinary_hamiltonian_to_dual_critical (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (G : E→ℝ) (p Q : E→E) (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (hQ : Continuous Q) (hPQ : LeftInverse p Q)
    (x : ℝ→E) (hx : ActualViterboHamiltonianCurve
      (actualViterboShiftedHamiltonianVelocity J k Q) T x) :
    ∃ f : ActualViterboLpForcing E T,
      fderiv ℝ (actualViterboNativeDualAction J k T hT G) f=0 ∧
        EqOn x (actualViterboPeriodicInverse J k T f) (Icc 0 T) ∧
        (f : ℝ→E) =ᵐ[actualViterboPeriodMeasure T] (fun t=>Q (x t)) := by
  let Z := actualViterboShiftedHamiltonianVelocity J k Q
  let u := fun t=>Q (x t)
  have hu : MemLp u 2 (actualViterboPeriodMeasure T) :=
    actual_viterbo_continuousOn_to_memLp T u (hQ.comp_continuousOn hx.1)
  let f := hu.toLp u
  have hf : (f : ℝ→E) =ᵐ[actualViterboPeriodMeasure T] u := hu.coeFn_toLp
  have hxI := (actual_viterbo_integral_iff_interior_ode Z
    (actual_viterbo_shifted_hamiltonian_velocity_continuous J k Q hQ) T hT x hx.1).mp hx.2.2
  have hxS : ActualViterboCyclicIntegralSolution J k T f x := by
    refine ⟨hx.1,hx.2.1,?_⟩
    intro s t hs hst ht
    rw [hxI s t hs hst ht]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hst]
    have hf' : (f : ℝ→E) =ᵐ[volume.restrict (Ioc s t)] u :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl) hf
    filter_upwards [hf'] with v hv
    change J (u v)-k•J (x v)=J (f v)-k•J (x v)
    rw [hv]
  have hxEq := (actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT hn f).2.2 x hxS
  refine ⟨f,?_,hxEq,hf⟩
  apply (actual_viterbo_native_dual_critical_ae_equation J hJ hJi k T hT hn G p hG hL f).mpr
  change ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),p (f t)=actualViterboPeriodicInverse J k T f t
  filter_upwards [hf,ae_restrict_mem measurableSet_Ioc] with t hft ht
  rw [hft]
  change p (Q (x t))=_
  rw [hPQ]
  exact hxEq (Ioc_subset_Icc_self ht)

#print axioms actual_viterbo_dual_critical_to_ordinary_hamiltonian
#print axioms actual_viterbo_ordinary_hamiltonian_to_dual_critical
end CannasHarness.Smooth.Ch11ViterboActualCriticalHamiltonianCorrespondence

