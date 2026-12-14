import CannasHarness.Chapter16ActualRegularProjectiveHypersurfaceGlobalFSLocalComparison

/-! Literal check of the same globally normalized form on the actual
single-equation zero subtype, and its genuine local compatibility. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace Topology ChartedSpace
open scoped Manifold ContDiff Topology
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots
  CannasHarness.Ch16HW12Log CannasHarness.Ch16ActualPotential CannasHarness.Ch17ActualKahlerProduct
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instRawActualRegularProjectiveGlobalFSAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_regular_projective_global_printed_FS
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
    (h : ActualProjectiveZeroEverywhereAffineRegular P)
    (x : ↥(actualHomogeneousProjectiveZero P)) (l : Fin (n+2)) (hl : x.val ∈ (C l).source) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let K := actualRegularProjectiveZeroNormalizedFSTensor P h
    NativeChartSmooth K.omega ∧ NativeChartClosed K.omega ∧ NativeChartSmooth K.gram ∧
    (∀ u : V n, u ≠ 0 → 0 < K.gram x u u) ∧
    (∀ u v : V n,
      let D : V n →L[ℝ] V (n+1) := mfderiv (𝓘(ℝ,V n)) 𝓘(ℝ,V (n+1))
        (Subtype.val : ↥(actualHomogeneousProjectiveZero P) → Q (n+1)) x
      let T : V (n+1) →L[ℝ] V (n+1) := mfderiv (𝓘(ℝ,V (n+1))) 𝓘(ℝ,V (n+1))
        (C l : Q (n+1) → V (n+1)) x.val
      (K.omega x u v : ℂ) = (Complex.I / 2) * potentialTruePartialDbarValue
        (hw12OriginalAffinePotential (n:=n)) (C l x.val) (T (D u)) (T (D v))) := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  let K := actualRegularProjectiveZeroNormalizedFSTensor P h
  exact ⟨K.smooth,K.closed,K.gram_smooth,K.gram_positive x,
    actualRegularProjectiveZeroNormalizedFSTensor_pivot_printed P h x l hl⟩

theorem raw_actual_regular_projective_global_FS_recovers_local
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
    (h : ActualProjectiveZeroEverywhereAffineRegular P)
    (x : ↥(actualHomogeneousProjectiveZero P))
    (A : NativeRegularProjectiveZeroWindow P x.val) (y : A.localParamOpens) (u v : V n) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let U : V n →L[ℝ] V n := mfderiv (𝓘(ℝ,V n)) 𝓘(ℝ,V n) A.localParamIntoZero y
    (actualRegularProjectiveZeroNormalizedFSTensor P h).omega (A.localParamIntoZero y) (U u) (U v) =
        (A.localParamNormalizedFSTensor).omega y u v ∧
    (actualRegularProjectiveZeroNormalizedFSTensor P h).hermitian (A.localParamIntoZero y) (U u) (U v) =
        (A.localParamNormalizedFSTensor).hermitian y u v :=
  actualRegularProjectiveZeroNormalizedFSTensor_local_compare P h x A y u v

#print axioms raw_actual_regular_projective_global_printed_FS
#print axioms raw_actual_regular_projective_global_FS_recovers_local
