import CannasHarness.CodexAIGCChapter17NativeComplexDeRhamCocyclePair
import CannasHarness.CodexAIGCChapter17NativeCoefficientPairQuotientAlgebra

/-! The literal complex de Rham quotient, after restricting scalars,
is identified with two actual real de Rham quotients in positive degree. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17CoefficientComparison

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The canonical real-linear equivalence of native de Rham quotients
sends a complex class to the real and imaginary coefficient classes. -/
def complexDeRhamRealEquivPair (k : ℕ) :
    ComplexDeRhamCohomology (E := E) (M := M) (k+1) ≃ₗ[ℝ]
      (DeRhamCohomology E M univ (k+1) × DeRhamCohomology E M univ (k+1)) := by
  let ZC := complexDeRhamCocycles (E := E) (M := M) (k+1)
  let ZR := deRhamCocycles E M univ (k+1)
  let P : Submodule ℂ ZC := (complexDeRhamBoundaries (E := E) (M := M) (k+1)).comap ZC.subtype
  let Q : Submodule ℝ ZR := (deRhamBoundaries E M univ (k+1)).comap ZR.subtype
  let e : ↥ZC ≃ₗ[ℝ] (↥ZR × ↥ZR) := complexCocyclesRealEquiv (E := E) (M := M) (k+1)
  have he : ∀ A : ↥ZC, A ∈ P ↔ (e A).1 ∈ Q ∧ (e A).2 ∈ Q := by
    intro A
    change A.val ∈ complexDeRhamBoundaries (E := E) (M := M) (k+1) ↔
      (realImagFormEquiv (k+1) A.val).1 ∈ deRhamBoundaries E M univ (k+1) ∧
      (realImagFormEquiv (k+1) A.val).2 ∈ deRhamBoundaries E M univ (k+1)
    exact complexBoundary_iff_realImag A.val
  letI : IsScalarTower ℝ ℂ ↥ZC := ⟨fun r c A ↦ by
    apply Subtype.ext
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    change (r • c) * A.val p v = r • (c * A.val p v)
    exact smul_mul_assoc r c _⟩
  let q := quotientOfCoefficientPair (V := ↥ZC) (W := ↥ZR) P Q e he
  exact q

end CannasHarness.Smooth.Ch17CoefficientComparison
