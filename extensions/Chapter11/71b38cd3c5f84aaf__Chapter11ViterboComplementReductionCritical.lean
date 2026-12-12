import CannasHarness.Chapter11ViterboAffineMinimizerLipschitzEnvelope
import Mathlib.LinearAlgebra.Projection

/-! A genuine Fréchet-differentiable reduced function, and the exact
bijection between its critical points and the critical points of the
original functional on the graph of the minimizing complement. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology Asymptotics
open scoped NNReal

namespace CannasHarness.Smooth.Ch11ViterboComplementReductionCritical
open Ch11ViterboAffineComplementMinimizer Ch11ViterboAffineMinimizerLipschitzEnvelope

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem viterbo_complement_reduced_critical_bijection
    (F : X→ℝ) (D : X→X→L[ℝ]ℝ) (hD : ∀x,HasFDerivAt F (D x) x)
    (G W : Submodule ℝ X) [CompleteSpace W] (hC : IsCompl G W) {c : ℝ}
    (hc : 0<c) (hS : ViterboSubspaceSupport F D W c) {C : ℝ≥0} (hLip : LipschitzWith C D) :
    let m : G→W := fun g=>viterboAffineComplementMinimizer F D hD W hc hS (g:X)
    let j : G→X := fun g=>(g:X)+(m g:X)
    let R : G→ℝ := F∘j
    LipschitzWith (viterboMinimizerLipschitzConstant C c hc) m ∧
      (∀ g : G, HasFDerivAt R ((D (j g)).comp G.subtypeL) g) ∧
      (∀ g : G, fderiv ℝ R g=0 ↔ D (j g)=0) ∧
      ∀ u : X, D u=0→∃! g : G,j g=u := by
  let m₀ := viterboAffineComplementMinimizer F D hD W hc hS
  let m : G→W := fun g=>m₀ (g:X)
  let j : G→X := fun g=>(g:X)+(m g:X)
  let R : G→ℝ := F∘j
  have hGL : LipschitzWith 1 (fun g : G=>(g:X)) := by
    apply LipschitzWith.of_dist_le_mul
    intro g g'
    change dist (g:X) (g':X) ≤ ((1:ℝ≥0):ℝ)*dist (g:X) (g':X)
    simp only [NNReal.coe_one,one_mul,le_refl]
  have hL : LipschitzWith (viterboMinimizerLipschitzConstant C c hc) m := by
    have hm := (viterbo_affine_complement_minimizer_lipschitz F D hD W hc hS hLip).comp hGL
    simpa only [mul_one,Function.comp_def,m,m₀] using hm
  have hR (g : G) : HasFDerivAt R ((D (j g)).comp G.subtypeL) g :=
    (viterbo_affine_envelope_hasFDerivAt F D hD W hc hS hLip (g:X)).comp g G.subtypeL.hasFDerivAt
  have hW (g : G) (v : W) : D (j g) (v:X)=0 :=
    (viterbo_affine_minimizer_spec F D hD W hc hS (g:X)).2 v
  have hCrit (g : G) : fderiv ℝ R g=0 ↔ D (j g)=0 := by
    rw [(hR g).fderiv]
    constructor
    · intro h
      have hG (v : G) : D (j g) (v:X)=0 :=
        congrArg (fun A : G→L[ℝ]ℝ=>A v) h
      apply ContinuousLinearMap.ext
      intro u
      let e := G.prodEquivOfIsCompl W hC
      let x := (e.symm u).1
      let y := (e.symm u).2
      have he : (x:X)+(y:X)=u := e.apply_symm_apply u
      rw [←he,map_add,hG x,hW g y]
      simp
    · intro h
      rw [h]
      rfl
  refine ⟨hL,hR,hCrit,?_⟩
  intro u hu
  let e := G.prodEquivOfIsCompl W hC
  let g := (e.symm u).1
  let w := (e.symm u).2
  have he : (g:X)+(w:X)=u := e.apply_symm_apply u
  have hEq : w=m g := by
    apply (viterbo_affine_critical_eq_minimizer F D hD W hc hS (g:X) w).mp
    intro v
    rw [he,hu]
    rfl
  change ∃! g' : G,j g'=u
  have h0 : j g=u := by
    change (g:X)+(m g:X)=u
    rw [←hEq]
    exact he
  refine ⟨g,h0,?_⟩
  intro g' hg'
  let p := G.projectionOnto W hC
  have hpr (v : G) : p (j v)=v := by
    change p ((v:X)+(m v:X))=v
    rw [map_add,Submodule.projectionOnto_apply_left,Submodule.projectionOnto_apply_right,add_zero]
  have h := congrArg p (hg'.trans h0.symm)
  rwa [hpr g',hpr g] at h

#print axioms viterbo_complement_reduced_critical_bijection
end CannasHarness.Smooth.Ch11ViterboComplementReductionCritical
