import CannasHarness.Chapter11ViterboActualNativeDualAction
import Mathlib.Topology.Order.ProjIcc

/-! Exact equivalence between an integral dynamics on a closed interval
and the ordinary differential equation on its interior. Endpoint matching
is kept as an independent actual property of the curve. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualContinuousHamiltonianCurve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ActualViterboHamiltonianCurve (Z : E→E) (T : ℝ) (x : ℝ→E) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x T=x 0 ∧ ∀t∈Ioo 0 T,HasDerivAt x (Z (x t)) t

def actualViterboShiftedHamiltonianVelocity (J : E→L[ℝ]E) (k : ℝ) (Q : E→E) (x : E) : E :=
  J (Q x)-k•J x

theorem actual_viterbo_shifted_hamiltonian_velocity_continuous (J : E→L[ℝ]E)
    (k : ℝ) (Q : E→E) (hQ : Continuous Q) :
    Continuous (actualViterboShiftedHamiltonianVelocity J k Q) :=
  (J.continuous.comp hQ).sub (continuous_const.smul J.continuous)

variable [CompleteSpace E]

theorem actual_viterbo_integral_iff_interior_ode (Z : E→E) (hZ : Continuous Z)
    (T : ℝ) (hT : 0≤T) (x : ℝ→E) (hx : ContinuousOn x (Icc 0 T)) :
    (∀t∈Ioo 0 T,HasDerivAt x (Z (x t)) t) ↔
      ∀ s t,0≤s→s≤t→t≤T→x t-x s=∫ u in s..t,Z (x u) := by
  constructor
  · intro h s t hs hst ht
    have hI : IntervalIntegrable (fun u=>Z (x u)) volume s t := by
      have hc := (hZ.comp_continuousOn hx).mono (Icc_subset_Icc hs ht)
      rw [←uIcc_of_le hst] at hc
      exact hc.intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (hx.mono (Icc_subset_Icc hs ht))
      (fun u hu=>h u ⟨hs.trans_lt hu.1,hu.2.trans_le ht⟩) hI).symm
  · intro h t ht
    let e := fun u=>Z (x (projIcc (0:ℝ) T hT u))
    have he : Continuous e :=
      hZ.comp ((continuousOn_iff_continuous_restrict.mp hx).comp continuous_projIcc)
    have hOn (u : ℝ) (hu : u∈Icc (0:ℝ) T) : e u=Z (x u) := by
      dsimp [e]
      rw [projIcc_of_mem hT hu]
    have hRep (u : ℝ) (hu : u∈Icc (0:ℝ) T) :
        x u=x 0+∫ v in (0:ℝ)..u,e v := by
      have hI : (∫ v in (0:ℝ)..u,e v)=(∫ v in (0:ℝ)..u,Z (x v)) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hu.1] at hv
        exact hOn v ⟨hv.1,hv.2.trans hu.2⟩
      rw [hI,←h 0 u le_rfl hu.1 hu.2]
      abel
    have hD := (intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable 0 t)
      he.stronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt).const_add (x 0)
    rw [hOn t ⟨ht.1.le,ht.2.le⟩] at hD
    apply hD.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hRep u ⟨hu.1.le,hu.2.le⟩

#print axioms actual_viterbo_shifted_hamiltonian_velocity_continuous
#print axioms actual_viterbo_integral_iff_interior_ode
end CannasHarness.Smooth.Ch11ViterboActualContinuousHamiltonianCurve

