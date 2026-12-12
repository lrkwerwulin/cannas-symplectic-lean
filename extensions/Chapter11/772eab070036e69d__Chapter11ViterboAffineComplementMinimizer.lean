import CannasHarness.Chapter11ViterboStrongSupportMinimization
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Construction of a unique minimizing complement coordinate on each
actual affine slice of a Banach space. This also gives the precise
restricted critical equation, not an assumed optimizer map. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology

namespace CannasHarness.Smooth.Ch11ViterboAffineComplementMinimizer
open Ch11ViterboStrongSupportMinimization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def ViterboSubspaceSupport (F : X→ℝ) (D : X→X→L[ℝ]ℝ) (W : Submodule ℝ X) (c : ℝ) : Prop :=
  ∀ x : X,∀ v : W,F x+D x v+c*‖v‖^2≤F (x+(v:X))

def viterboAffineFunction (F : X→ℝ) (W : Submodule ℝ X) (g : X) (u : W) : ℝ :=
  F (g+(u:X))

def viterboAffineDerivative (D : X→X→L[ℝ]ℝ) (W : Submodule ℝ X) (g : X)
    (u : W) : W→L[ℝ]ℝ :=
  (D (g+(u:X))).comp W.subtypeL

theorem viterbo_affine_complement_hasFDerivAt (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (hD : ∀x,HasFDerivAt F (D x) x) (W : Submodule ℝ X) (g : X) (w : W) :
    HasFDerivAt (viterboAffineFunction F W g) (viterboAffineDerivative D W g w) w := by
  have hL : HasFDerivAt (fun u : W=>g+(u:X)) W.subtypeL w :=
    W.subtypeL.hasFDerivAt.const_add g
  exact (hD (g+(w:X))).comp w hL

theorem viterbo_affine_strong_support (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (W : Submodule ℝ X) {c : ℝ} (hS : ViterboSubspaceSupport F D W c) (g : X) :
    ViterboStrongSupport (viterboAffineFunction F W g) (viterboAffineDerivative D W g) c := by
  intro x u
  change F (g+(x:X))+D (g+(x:X)) (u:X)+c*‖u‖^2≤F (g+((x+u:W):X))
  rw [Submodule.coe_add,←add_assoc]
  exact hS (g+(x:X)) u

theorem viterbo_affine_minimum_exists_unique (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (hD : ∀x,HasFDerivAt F (D x) x) (W : Submodule ℝ X) [CompleteSpace W] {c : ℝ}
    (hc : 0<c) (hS : ViterboSubspaceSupport F D W c) (g : X) :
    ∃! w : W, (∀ v : W,F (g+(w:X))≤F (g+(v:X))) ∧ ∀ v : W,D (g+(w:X)) v=0 := by
  obtain ⟨w,hM,hU⟩ := viterbo_strong_support_minimum_exists_unique
    (viterboAffineFunction F W g) (viterboAffineDerivative D W g) hc
    (viterbo_affine_strong_support F D W hS g) (viterbo_affine_complement_hasFDerivAt F D hD W g)
  refine ⟨w,⟨hM.1,?_⟩,?_⟩
  · intro v
    exact congrArg (fun f : W→L[ℝ]ℝ=>f v) hM.2
  · intro v hv
    apply hU
    refine ⟨hv.1,ContinuousLinearMap.ext fun z=>?_⟩
    exact hv.2 z

def viterboAffineComplementMinimizer (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (hD : ∀x,HasFDerivAt F (D x) x) (W : Submodule ℝ X) [CompleteSpace W] {c : ℝ}
    (hc : 0<c) (hS : ViterboSubspaceSupport F D W c) (g : X) : W :=
  Classical.choose (viterbo_affine_minimum_exists_unique F D hD W hc hS g).exists

theorem viterbo_affine_minimizer_spec (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (hD : ∀x,HasFDerivAt F (D x) x) (W : Submodule ℝ X) [CompleteSpace W] {c : ℝ}
    (hc : 0<c) (hS : ViterboSubspaceSupport F D W c) (g : X) :
    let m := viterboAffineComplementMinimizer F D hD W hc hS g
    (∀ v : W,F (g+(m:X))≤F (g+(v:X))) ∧ ∀ v : W,D (g+(m:X)) v=0 :=
  Classical.choose_spec (viterbo_affine_minimum_exists_unique F D hD W hc hS g).exists

theorem viterbo_affine_critical_eq_minimizer (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (hD : ∀x,HasFDerivAt F (D x) x) (W : Submodule ℝ X) [CompleteSpace W] {c : ℝ}
    (hc : 0<c) (hS : ViterboSubspaceSupport F D W c) (g : X) (u : W) :
    (∀ v : W,D (g+(u:X)) v=0)↔u=viterboAffineComplementMinimizer F D hD W hc hS g := by
  let m := viterboAffineComplementMinimizer F D hD W hc hS g
  change (∀ v : W,D (g+(u:X)) v=0)↔u=m
  constructor
  · intro h
    have hMin : ∀ v : W,F (g+(u:X))≤F (g+(v:X)) := by
      intro v
      have hp := hS (g+(u:X)) (v-u)
      rw [h,add_zero,Submodule.coe_sub,add_assoc,add_sub_cancel] at hp
      exact (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))).trans hp
    exact viterbo_strong_support_minimizer_unique
      (viterboAffineFunction F W g) (viterboAffineDerivative D W g) hc
      (viterbo_affine_strong_support F D W hS g)
      (viterbo_affine_minimizer_spec F D hD W hc hS g).1 hMin
  · rintro rfl
    exact (viterbo_affine_minimizer_spec F D hD W hc hS g).2

theorem viterbo_subspace_derivative_strong_monotone (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (W : Submodule ℝ X) {c : ℝ} (hS : ViterboSubspaceSupport F D W c)
    (x : X) (v : W) :
    2*c*‖v‖^2≤(D (x+(v:X))-D x) (v:X) := by
  have h₁ := hS x v
  have h₂ := hS (x+(v:X)) (-v)
  rw [Submodule.coe_neg,add_neg_cancel_right,map_neg,norm_neg] at h₂
  change 2*c*‖v‖^2≤D (x+(v:X)) (v:X)-D x (v:X)
  linarith only [h₁,h₂]

#print axioms viterbo_affine_minimum_exists_unique
#print axioms viterbo_affine_minimizer_spec
#print axioms viterbo_affine_critical_eq_minimizer
#print axioms viterbo_subspace_derivative_strong_monotone
end CannasHarness.Smooth.Ch11ViterboAffineComplementMinimizer
