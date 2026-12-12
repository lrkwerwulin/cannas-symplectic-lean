import CannasHarness.CodexAIGCChapter17NativeComplexDeRhamQuotient
import CannasHarness.CodexAIGCChapter17NativeDegreeOneHodgeParity

/-! With the genuine comparison of actual quotient cohomologies available,
the real Betti parity follows conditionally from the actual Hodge statement.
The analytic existence/decomposition theorem is not assumed proved. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17CoefficientComparison
open Ch17DegreeOneHodgeParity

private theorem finite_real_of_pair
    {C H : Type*} [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup H] [Module ℝ H] (e : C ≃ₗ[ℝ] (H × H)) : FiniteDimensional ℝ H := by
  letI : FiniteDimensional ℝ C := FiniteDimensional.complexToReal C
  letI : FiniteDimensional ℝ (H × H) := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  exact FiniteDimensional.of_surjective (LinearMap.fst ℝ H H) (fun x ↦ ⟨(x,0),rfl⟩)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem complexDeRham_finrank_eq_real (k : ℕ)
    [FiniteDimensional ℝ (DeRhamCohomology E M univ (k+1))] :
    finrank ℂ (ComplexDeRhamCohomology (E := E) (M := M) (k+1)) =
      finrank ℝ (DeRhamCohomology E M univ (k+1)) := by
  have h := (complexDeRhamRealEquivPair (E := E) (M := M) k).finrank_eq
  rw [finrank_real_of_complex,Module.finrank_prod] at h
  omega

theorem realDegreeOne_even_of_actual_hodgeDecomposition [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
    (J : AlmostComplexStructure E M) (w : SymplecticForm E M)
    (hHd : hodgeDecompositionStatement J w) (hK : IsKahler J w) :
    Even (finrank ℝ (DeRhamCohomology E M univ 1)) := by
  let H := DeRhamCohomology E M univ 1
  let C := ComplexDeRhamCohomology (E := E) (M := M) 1
  obtain ⟨hD,_,hF⟩ := hHd hK
  let D (i : Fin 2) := DolbeaultCohomology J i.val (1-i.val)
  letI : ∀ i, AddCommGroup (D i) := fun _ ↦ inferInstance
  letI : ∀ i, Module ℂ (D i) := fun _ ↦ inferInstance
  letI : ∀ i, FiniteDimensional ℂ (D i) := fun i ↦ hF i.val (1-i.val)
  let e : C ≃ₗ[ℂ] (∀ i, D i) := Classical.choice (hD 1)
  letI : FiniteDimensional ℂ C := FiniteDimensional.of_injective e.toLinearMap e.injective
  let e' : C ≃ₗ[ℝ] (H × H) := complexDeRhamRealEquivPair (E := E) (M := M) 0
  letI : FiniteDimensional ℝ H := finite_real_of_pair e'
  rw [← complexDeRham_finrank_eq_real (E := E) (M := M) 0]
  exact complexDegreeOne_even_of_hodgeDecomposition J w hHd hK

theorem noKahler_of_hodgeDecomposition_finrank_three [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
    (h₁ : finrank ℝ (DeRhamCohomology E M univ 1) = 3)
    (J : AlmostComplexStructure E M) (w : SymplecticForm E M)
    (hHd : hodgeDecompositionStatement J w) : ¬ IsKahler J w := by
  intro hK
  have hp := realDegreeOne_even_of_actual_hodgeDecomposition J w hHd hK
  rw [h₁] at hp
  exact (by decide : ¬ Even (3:ℕ)) hp

end CannasHarness.Smooth.Ch17CoefficientComparison
