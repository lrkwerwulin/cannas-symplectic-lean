import CannasHarness.CodexAIGCUnnumbered26InverseContraction

/-! # Two-dimensional integrability
Cannas da Silva §18.4, physical PDF 118:b005, general criterion.
The specific pendulum and oscillator models are not developed here. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped ContDiff Manifold Bundle
open Set Bundle

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- In real dimension two the Hamiltonian itself suffices as the
one independent integral, provided its vector field is nonzero densely. -/
theorem HamiltonianSystem.completelyIntegrable_of_dense_nonfixed_two
    (S : HamiltonianSystem E M) (hdim : Module.finrank ℝ E = 2)
    (hdense : Dense {p : M | hamiltonianVector S.symplectic S.hamiltonian p ≠ 0}) :
    S.IsCompletelyIntegrable := by
  classical
  obtain ⟨X, hX, _⟩ := Ch26HamiltonianExact.hamiltonianVector_hasSmoothRepresentative
    S.symplectic ⟨S.hamiltonian, S.smooth⟩
  have hself : poissonBracket S.symplectic S.hamiltonian S.hamiltonian = 0 := by
    funext p
    change (S.symplectic.form p) ![hamiltonianVector S.symplectic S.hamiltonian p,
      hamiltonianVector S.symplectic S.hamiltonian p] = 0
    exact (S.symplectic.form p).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hsec : Continuous (fun p ↦ (⟨p, X.atPoint p⟩ : TangentBundle 𝓘(ℝ,E) M)) :=
    X.smooth.continuous
  have hopen : IsOpen {p : M | hamiltonianVector S.symplectic S.hamiltonian p ≠ 0} := by
    refine isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_
    let T := trivializationAt E (fun q : M ↦ TangentSpace 𝓘(ℝ,E) q) p
    have hpT : p ∈ T.baseSet := mem_baseSet_trivializationAt E _ p
    have hcoord : ContinuousAt (fun q ↦ (T ⟨q, X.atPoint q⟩).2) p :=
      (FiberBundle.continuousAt_section E p).mp hsec.continuousAt
    have hn : (T ⟨p, X.atPoint p⟩).2 ≠ 0 := by
      rw [T.apply_eq_prod_continuousLinearEquivAt ℝ p hpT]
      simpa only [Ne, EmbeddingLike.map_eq_zero_iff, hX, mem_setOf_eq] using hp
    have he : {q : M | (T ⟨q, X.atPoint q⟩).2 ≠ 0} ∈ nhds p :=
      hcoord.preimage_mem_nhds (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hn)
    filter_upwards [he, T.open_baseSet.mem_nhds hpT] with q hq hqT
    intro hz
    apply hq
    rw [T.apply_eq_prod_continuousLinearEquivAt ℝ q hqT]
    change (T.continuousLinearEquivAt ℝ q hqT) (X.atPoint q) = 0
    rw [hX]
    change (T.continuousLinearEquivAt ℝ q hqT)
      (hamiltonianVector S.symplectic S.hamiltonian q) = 0
    rw [show hamiltonianVector S.symplectic S.hamiltonian q = 0 from hz, map_zero]
  refine ⟨1, 0, fun _ ↦ S.hamiltonian, rfl, ?_, rfl, fun _ ↦ S.smooth,
    fun _ ↦ hself, fun _ _ ↦ hself, _, hopen, hdense, ?_⟩
  · simpa using hdim.symm
  · intro p hp
    rw [linearIndependent_unique_iff]
    intro heq
    have hd : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) S.hamiltonian p = 0 := by
      ext v
      exact LinearMap.congr_fun heq v
    apply hp
    unfold hamiltonianVector
    rw [hd]
    change (contractionEquiv S.symplectic p).symm
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
        (F := ℝ) (0 : Fin 1)) 0) = 0
    rw [map_zero, map_zero]

#print axioms HamiltonianSystem.completelyIntegrable_of_dense_nonfixed_two
end CannasHarness.Smooth
