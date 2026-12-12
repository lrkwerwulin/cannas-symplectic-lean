import CannasHarness.CodexAIGCDolbeault
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The exact degree-one numerical consequence of a *provided* actual
Hodge decomposition and conjugate symmetry on the native cohomology.
No elliptic theorem, Hodge decomposition or underlying real/complex
cohomology comparison is assumed to have been proved here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Module
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch17DegreeOneHodgeParity

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] [CompactSpace X]

/-- The genuine complex degree-one de Rham dimension is even if the
source's actual cohomological (not merely numerical) Hodge statement holds. -/
theorem complexDegreeOne_even_of_hodgeDecomposition
    (J : AlmostComplexStructure E X) (w : SymplecticForm E X)
    (hHd : hodgeDecompositionStatement J w) (hK : IsKahler J w) :
    Even (finrank ℂ (ComplexDeRhamCohomology (E := E) (M := X) 1)) := by
  classical
  obtain ⟨hDec,hSym,hFin⟩ := hHd hK
  let D (i : Fin 2) := DolbeaultCohomology J i.val (1-i.val)
  letI : ∀ i, AddCommGroup (D i) := fun _ ↦ inferInstance
  letI : ∀ i, Module ℂ (D i) := fun _ ↦ inferInstance
  letI : ∀ i, FiniteDimensional ℂ (D i) := fun i ↦ hFin i.val (1-i.val)
  let e : ComplexDeRhamCohomology (E := E) (M := X) 1 ≃ₗ[ℂ] (∀ i, D i) :=
    Classical.choice (hDec 1)
  obtain ⟨s,_⟩ := hSym 0 1
  have hEq := s.finrank_eq
  rw [finrank_real_of_complex,finrank_real_of_complex] at hEq
  have hB : finrank ℂ (D 0) = finrank ℂ (D 1) := by
    change 2 * finrank ℂ (D 0) = 2 * finrank ℂ (D 1) at hEq
    omega
  have he := e.finrank_eq
  rw [finrank_pi_fintype ℂ,Fin.sum_univ_two,hB] at he
  exact ⟨finrank ℂ (D 1), he⟩

end CannasHarness.Smooth.Ch17DegreeOneHodgeParity
