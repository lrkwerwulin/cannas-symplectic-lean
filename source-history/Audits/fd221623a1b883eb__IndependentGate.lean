import CannasHarness.Chapter24ActualFiniteNoetherCounterexample
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Ch24NoetherRaw
open Smooth Smooth.Ch24NoetherCounterexample

theorem raw01_LITERAL_Noether24_1_refutation :
    ¬ noetherPrintedStatement regularAction discreteSymplectic
      (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) observable := literalNoether24_1_refuted

theorem raw02_ACTUAL_hamiltonian_G_space : regularAction.IsHamiltonian discreteSymplectic :=
  ⟨regularAction_symplectic,fun _ => (0 : ZeroModel →L[ℝ] ℝ),actual_zero_momentMap⟩

theorem raw03_ACTUAL_noninvariance_values :
    observable (regularAction.action Ch24NoetherCounterexample.flip 1) = 1 ∧ observable 1 = 0 := by
  constructor
  · change observable (Ch24NoetherCounterexample.flip*1) = 1
    rw [mul_one]
    exact if_neg flip_ne_one
  · exact if_pos rfl

theorem raw04_REAL_conservation_without_invariance :
    MomentMapConserved discreteSymplectic (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) observable ∧
      ¬ regularAction.IsIntegralOfMotion observable :=
  ⟨actual_moment_conserved,observable_not_invariant⟩

theorem raw05_NATIVE_symplectic_manifold : Form.IsSymplectic discreteSymplectic.form :=
  discreteSymplectic.isSymplectic

theorem raw06_NATIVE_compact_finite_Lie_group_and_dimension :
    LieGroup 𝓘(ℝ,ZeroModel) ∞ Two ∧ CompactSpace Two ∧ T2Space Two ∧
      Module.finrank ℝ ZeroModel = 0 ∧ Fintype.card Two = 2 := by
  refine ⟨inferInstance,inferInstance,inferInstance,?_,?_⟩
  · simp [ZeroModel]
  · decide

theorem raw07_NONVACUOUS_all_initial_global_Hamiltonian_trajectories :
    ∀ p : Two, IsMIntegralCurve (I := 𝓘(ℝ,ZeroModel)) (fun _ : ℝ => p)
      (hamiltonianVector discreteSymplectic observable) := actual_constant_global_trajectory

theorem raw08_NATIVE_smooth_function_and_equivariant_moment_map :
    ContMDiff 𝓘(ℝ,ZeroModel) 𝓘(ℝ,ℝ) ∞ observable ∧
      IsMomentMap regularAction discreteSymplectic (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) :=
  ⟨observable_smooth,actual_zero_momentMap⟩

#print axioms raw01_LITERAL_Noether24_1_refutation
#print axioms raw02_ACTUAL_hamiltonian_G_space
#print axioms raw03_ACTUAL_noninvariance_values
#print axioms raw04_REAL_conservation_without_invariance
#print axioms raw05_NATIVE_symplectic_manifold
#print axioms raw06_NATIVE_compact_finite_Lie_group_and_dimension
#print axioms raw07_NONVACUOUS_all_initial_global_Hamiltonian_trajectories
#print axioms raw08_NATIVE_smooth_function_and_equivariant_moment_map
end CannasHarness.Ch24NoetherRaw
