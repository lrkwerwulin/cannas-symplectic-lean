import CannasHarness.Chapter18PuncturedPlaneOriginalSaturatedObstruction

/-! Independent original-system witness. The original symplectic
form and vector field are the stated formulas, every actual maximal
clock is real-time complete, and the original full one-integral map
cannot have a base-preserving homeomorphic trivialization of its
whole preimage on any open window around zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace RawPuncturedPlaneCompleteSaturatedCounterexample
open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular CannasHarness.Smooth.Ch18PuncturedPlane
local notation "P" => (ℝ×ℝ)
local notation "Y" => (Fin 1→ℝ)
local notation "A" => actualPuncturedHamiltonianData

theorem raw_connected_fully_complete_regular_puncture_not_saturated_bundle :
    ConnectedSpace PuncturedPlane ∧ Module.finrank ℝ P=2 ∧
    (∀ p : PuncturedPlane,
      (actualJointIntegralMap (A).f p) 0=p.val.1 ∧
      Surjective (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,Y) (actualJointIntegralMap (A).f) p) ∧
      (show P from ((A).field 0).atPoint p)=(0,(p.val.1^2+p.val.2^2)/(1+(p.val.1^2+p.val.2^2))) ∧
      (∀ u v : P, Form.eval₂ (A).form.form p u v =
        ((1+(p.val.1^2+p.val.2^2))/(p.val.1^2+p.val.2^2))*(u.2*v.1-v.2*u.1)) ∧
      ∀ t : ℝ, t∈(A).domain 0 p) ∧
    connectedComponent positivePoint=positiveHalf ∧ connectedComponent negativePoint=negativeHalf ∧
    positiveHalf≠negativeHalf ∧
    (∀ (b:ℝ) (_hb : b≠0) (q : PuncturedPlaneFiber b), connectedComponent q=univ) ∧
    (∀ (b:ℝ) (q : (A).level (scalarJointHomeomorph b)), ¬IsCompact (connectedComponent q)) ∧
    ¬(∃ U : Opens Y, (0:Y)∈U ∧
      ∃ e : {p : PuncturedPlane // actualJointIntegralMap (A).f p∈U} ≃ₜ (U×(A).level 0),
        ∀ p, (e p).1.val=actualJointIntegralMap (A).f p.val) := by
  refine ⟨puncturedPlane_connected,by simp [Module.finrank_prod],?_,
    zeroFiber_exactly_two_components.1,zeroFiber_exactly_two_components.2.1,
    zeroFiber_exactly_two_components.2.2.1,?_,originalJointFiber_component_not_compact,
    no_originalJointMap_saturated_triviality_at_zero⟩
  · intro p
    exact ⟨rfl,actualPunctured_jointMap_all_regular p,rfl,
      actualPuncturedForm_eval p,fun t => actualPunctured_all_original_maximal_clocks_complete 0 p ▸ mem_univ t⟩
  · intro b hb q
    letI := puncturedNonzeroFiber_connected hb
    exact eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (mem_univ q))

#print axioms raw_connected_fully_complete_regular_puncture_not_saturated_bundle
end RawPuncturedPlaneCompleteSaturatedCounterexample
