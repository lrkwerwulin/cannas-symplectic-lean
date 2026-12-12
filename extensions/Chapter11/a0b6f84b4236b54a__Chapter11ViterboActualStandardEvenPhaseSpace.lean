import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Literal standard Euclidean symplectic coordinates in every
even dimension, with q and p stored in their two finite index
blocks. The standard bilinear symplectic tensor and the exact
orthogonal complex structure are verified together. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace CannasHarness.Smooth.Ch11ViterboActualStandardEvenPhaseSpace

abbrev ActualViterboStandardPhase (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

def actualViterboStandardPhaseJ (n : ℕ) :
    ActualViterboStandardPhase n→L[ℝ]ActualViterboStandardPhase n :=
  (show ActualViterboStandardPhase n→ₗ[ℝ]ActualViterboStandardPhase n from {
    toFun := fun x=>WithLp.toLp 2 (Sum.elim (fun k=> -x (Sum.inr k)) (fun k=>x (Sum.inl k)))
    map_add' := by
      intro u v
      apply PiLp.ext
      intro k
      cases k with
      | inl k => change -(u (Sum.inr k)+v (Sum.inr k))=-u (Sum.inr k)+ -v (Sum.inr k); exact neg_add _ _
      | inr k => rfl
    map_smul' := by
      intro c v
      apply PiLp.ext
      intro k
      cases k with
      | inl k => change -(c*v (Sum.inr k))=c*(-v (Sum.inr k)); ring
      | inr k => rfl
  }).toContinuousLinearMap

theorem actual_viterbo_standard_phase_J_q (n : ℕ) (x : ActualViterboStandardPhase n) (k : Fin n) :
    actualViterboStandardPhaseJ n x (Sum.inl k)=-x (Sum.inr k) := rfl

theorem actual_viterbo_standard_phase_J_p (n : ℕ) (x : ActualViterboStandardPhase n) (k : Fin n) :
    actualViterboStandardPhaseJ n x (Sum.inr k)=x (Sum.inl k) := rfl

theorem actual_viterbo_standard_phase_J_square (n : ℕ) (x : ActualViterboStandardPhase n) :
    actualViterboStandardPhaseJ n (actualViterboStandardPhaseJ n x)=-x := by
  apply PiLp.ext
  intro k
  cases k <;> rfl

theorem actual_viterbo_standard_phase_J_orthogonal (n : ℕ) (x : ActualViterboStandardPhase n) :
    ‖actualViterboStandardPhaseJ n x‖=‖x‖ := by
  have h : ‖actualViterboStandardPhaseJ n x‖^2=‖x‖^2 := by
    simp only [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fintype.sum_sum_type,
      actual_viterbo_standard_phase_J_q,actual_viterbo_standard_phase_J_p,neg_mul_neg]
    rw [add_comm]
  exact (pow_left_strictMonoOn₀ (n:=2) (by decide)).injOn (norm_nonneg _) (norm_nonneg _) h

theorem actual_viterbo_standard_phase_J_standard_pairing
    (n : ℕ) (x y : ActualViterboStandardPhase n) :
    inner ℝ (actualViterboStandardPhaseJ n x) y=
      ∑ k : Fin n,(x (Sum.inl k)*y (Sum.inr k)-x (Sum.inr k)*y (Sum.inl k)) := by
  simp only [PiLp.inner_apply,Real.inner_apply,Fintype.sum_sum_type,actual_viterbo_standard_phase_J_q,
    actual_viterbo_standard_phase_J_p,Finset.sum_sub_distrib]
  rw [sub_eq_add_neg,add_comm,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms actual_viterbo_standard_phase_J_square
#print axioms actual_viterbo_standard_phase_J_orthogonal
#print axioms actual_viterbo_standard_phase_J_standard_pairing
end CannasHarness.Smooth.Ch11ViterboActualStandardEvenPhaseSpace
