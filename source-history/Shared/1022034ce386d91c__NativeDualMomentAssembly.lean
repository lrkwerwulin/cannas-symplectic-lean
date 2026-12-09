import CannasHarness.NativeMomentConeAssembly
import Mathlib.LinearAlgebra.Dual.Defs

noncomputable section
open Set
namespace CannasHarness.NativeDualMomentAssembly
open NativeWeightedTransfer NativeMomentConeAssembly

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

/-- Algebraic dual covectors acquire their canonical continuous dual
realization in finite dimension, without choosing coordinates. -/
abbrev strongify : Module.Dual ℝ L ≃ₗ[ℝ] StrongDual ℝ L :=
  LinearMap.toContinuousLinearMap

/-- Every scalar functional on the continuous dual is evaluation at
a Lie-algebra direction. The proof uses the actual double-dual equivalence. -/
theorem scalarOnStrongDual_exists_direction (l : StrongDual ℝ L →L[ℝ] ℝ) :
    ∃ ξ : L, ∀ m : StrongDual ℝ L, l m = m ξ := by
  let v : Module.Dual ℝ (Module.Dual ℝ L) := l.toLinearMap.comp (strongify (L := L)).toLinearMap
  let ξ : L := (Module.evalEquiv ℝ L).symm v
  refine ⟨ξ,fun m => ?_⟩
  let a : Module.Dual ℝ L := (strongify (L := L)).symm m
  have he := Module.apply_evalEquiv_symm_apply ℝ L a v
  change a ξ = l ((strongify (L := L)) a) at he
  rw [show (strongify (L := L)) a = m from (strongify (L := L)).apply_symm_apply m] at he
  exact he.symm

variable {X : Type*} [TopologicalSpace X]

/-- The scalar-fiber hypothesis in the native local-to-global criterion
can be given in the textbook's literal direction-pairing formulation. -/
theorem scalar_preconnected_levels_of_directions (μ : X → StrongDual ℝ L)
    (h : ∀ (ξ : L) (a : ℝ), IsPreconnected {x : X | μ x ξ = a}) :
    ∀ (l : StrongDual ℝ L →L[ℝ] ℝ) a, IsPreconnected ((l ∘ μ) ⁻¹' ({a} : Set ℝ)) := by
  intro l a
  obtain ⟨ξ,hξ⟩ := scalarOnStrongDual_exists_direction l
  have he : (l ∘ μ) ⁻¹' ({a} : Set ℝ) = {x | μ x ξ = a} := by
    ext x
    change (l (μ x) = a) ↔ (μ x ξ = a)
    rw [hξ]
  rw [he]
  exact h ξ a

/-- The moment-map target is the genuine finite-dimensional continuous
dual, and the scalar hypotheses are exactly the momentum components. -/
theorem polytope_and_fibers_of_moment_direction_levels
    [CompactSpace X] [ConnectedSpace X] [T2Space X] {μ : X → StrongDual ℝ L}
    (hμ : Continuous μ) (d : ∀ x, DiagonalChartAt μ x)
    (h : ∀ (ξ : L) (a : ℝ), IsPreconnected {x : X | μ x ξ = a}) :
    ((range μ).extremePoints ℝ).Finite ∧
      convexHull ℝ ((range μ).extremePoints ℝ) = range μ ∧
      ∀ y, (μ ⁻¹' {y}).Nonempty → IsConnected (μ ⁻¹' {y}) :=
  finite_polytope_and_connected_fibers_of_diagonalCharts hμ d
    (scalar_preconnected_levels_of_directions μ h)

end CannasHarness.NativeDualMomentAssembly
