import CannasHarness.Chapter16ActualProjectiveFSNondegeneracy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Ch16HW12Log
open CannasHarness.Ch17ActualKahlerProduct
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

theorem actualCannasCh16Raw_literal_finite_affine_FS_diagonal (n : ℕ) (z v : HW12ChartCoord n) :
    hw12ActualAmbientFS z ![v,modelJ (HW12ChartCoord n) v] =
      ((hw12OriginalAffineSquareSum z + 1) * hw12OriginalAffineSquareSum v -
        Complex.normSq (hw12FSFiniteHermitian z v)) / (hw12OriginalAffineSquareSum z + 1)^2 :=
  hw12ActualAmbientFS_Hermitian_diagonal z v

theorem actualCannasCh16Raw_literal_projective_FS_positive_and_nondegenerate (n : ℕ)
    (q : ActualOrdinaryProjective (n+1)) (u : TangentSpace (𝓘(ℝ,HW12ChartCoord n)) q)
    (hu : u ≠ 0) :
    0 < hw12ActualProjectiveGlobalPointwiseFS n q ![u,tangentJ q u] ∧
      ¬ (∀ v : TangentSpace (𝓘(ℝ,HW12ChartCoord n)) q,
        hw12ActualProjectiveGlobalPointwiseFS n q ![u,v] = 0) :=
  ⟨hw12ActualProjective_global_FS_positive q u hu,
    fun h => hu (hw12ActualProjective_global_FS_nondegenerate q u h)⟩

#print axioms actualCannasCh16Raw_literal_finite_affine_FS_diagonal
#print axioms actualCannasCh16Raw_literal_projective_FS_positive_and_nondegenerate
