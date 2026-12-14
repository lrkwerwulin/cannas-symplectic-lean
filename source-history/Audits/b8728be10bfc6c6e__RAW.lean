import CannasHarness.Chapter18SingleStartPuncturedFlowObstruction

/-! Independently assert the author's single-start hypotheses in the literal
native symplectic manifold and the contradictory finite-time calculation
for the ORIGINAL global action, not a restriction on unrelated actions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace RawOriginalCannasThm1812SingleStart
open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular
open CannasHarness.Smooth.Ch18SingleStartPunctured

local notation "IP" => 𝓘(ℝ,Phase)
local notation "IQ" => 𝓘(ℝ,Config)
local notation "Patch" => puncturedPhase

theorem raw_literal_thm18_12a_single_start_original_generator_obstruction :
    ∃ S : ActualJointHamiltonianData 2 Phase Patch,
      ∃ p : JointLevel (actualJointIntegralMap S.f) (0:Config),
        Module.finrank ℝ Phase = 4 ∧
        (∀ x : Patch, Surjective (mfderiv IP IQ (actualJointIntegralMap S.f) x)) ∧
        (∀ (x : Patch) (u v : Phase), Form.eval₂ S.form.form x u v =
          ∑ i : Index, (u.1 i * v.2 i - u.2 i * v.1 i)) ∧
        (∀ (x : Patch) (i : Index), S.f i x = x.val.2 i) ∧
        PathConnectedSpace (JointLevel (actualJointIntegralMap S.f) (0:Config)) ∧
        (∀ i : Index, ∃ γ : ℝ → Patch,
          γ 0 = p.val ∧ IsMIntegralCurve (I := IP) γ (S.field i).atPoint) ∧
        (S.domain (1:Index) (S.clock (0:Index) 1 p.val) = Iio (1:ℝ)) ∧
        ¬ ∃ A : AddAction Config (JointLevel (actualJointIntegralMap S.f) (0:Config)),
          ∀ (i : Index) (q : JointLevel (actualJointIntegralMap S.f) (0:Config)),
            IsMIntegralCurve (I := IP) (fun t : ℝ => (A.vadd (t • unitConfig i) q).val) (S.field i).atPoint := by
  refine ⟨actualPuncturedHamiltonian,actualLevelOrigin,?_,actual_punctured_regular_value,
    ?_,fun _ _ => rfl,actual_zero_level_pathConnected,both_original_fields_complete_at_initialPoint,
    second_clock_blocks_after_first_complete_clock,no_global_real_action_with_original_Hamiltonian_generators⟩
  · exact punctured_phase_finrank
  · intro x u v
    change standardPhaseTensor ![u,v] = _
    exact standardPhaseTensor_eval u v

#print axioms raw_literal_thm18_12a_single_start_original_generator_obstruction
end RawOriginalCannasThm1812SingleStart
