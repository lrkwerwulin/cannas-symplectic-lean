import CannasHarness.CodexAIGCHamiltonian

/-! # A four-dimensional integrability criterion
Cannas da Silva §18.4, physical PDF 118:b006, first sentence.
This does not assert the separate spherical pendulum example. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem integrableFour_poisson_self (w : SymplecticForm E M) (f : M → ℝ) :
    poissonBracket w f f = 0 := by
  funext p
  change (w.form p) ![hamiltonianVector w f p, hamiltonianVector w f p] = 0
  exact (w.form p).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

private theorem integrableFour_poisson_flip (w : SymplecticForm E M) (f g : M → ℝ) :
    poissonBracket w f g = -poissonBracket w g f := by
  funext p
  simp only [poissonBracket, Pi.neg_apply, Form.eval₂]
  change (w.form p).toAlternatingMap ![hamiltonianVector w f p, hamiltonianVector w g p] =
    -(w.form p).toAlternatingMap ![hamiltonianVector w g p, hamiltonianVector w f p]
  have hs : ![hamiltonianVector w g p, hamiltonianVector w f p] ∘ Equiv.swap (0 : Fin 2) 1 =
      ![hamiltonianVector w f p, hamiltonianVector w g p] := by
    funext i
    fin_cases i <;> rfl
  rw [← hs, (w.form p).toAlternatingMap.map_swap _ (by decide)]

/-- The independent integral of motion gives the second member of a
half-dimensional involutive family on the same four-dimensional manifold. -/
theorem HamiltonianSystem.completelyIntegrable_of_firstIntegral_four
    (S : HamiltonianSystem E M) (hdim : Module.finrank ℝ E = 4)
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hcomm : poissonBracket S.symplectic f S.hamiltonian = 0)
    (hind : ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
      LinearIndependent ℝ
        (fun i : Fin 2 ↦ (show E →ₗ[ℝ] ℝ from (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          (![S.hamiltonian, f] i) p).toLinearMap))) :
    S.IsCompletelyIntegrable := by
  refine ⟨2, 0, ![S.hamiltonian, f], rfl, ?_, rfl, ?_, ?_, ?_, hind⟩
  · simpa using hdim.symm
  · intro i
    fin_cases i
    · exact S.smooth
    · exact hf
  · intro i
    fin_cases i
    · exact integrableFour_poisson_self _ _
    · exact hcomm
  · intro i j
    fin_cases i <;> fin_cases j
    · exact integrableFour_poisson_self _ _
    · change poissonBracket S.symplectic S.hamiltonian f = 0
      rw [integrableFour_poisson_flip, hcomm, neg_zero]
    · exact hcomm
    · exact integrableFour_poisson_self _ _

#print axioms HamiltonianSystem.completelyIntegrable_of_firstIntegral_four
end CannasHarness.Smooth
