import CannasHarness.Chapter24ActualFirstLevelOrbitSmoothOverlap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A common model extracted from the actual action jet's continuous
linear equivalence. No new dimension condition is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOrbitCommonModel

open Ch24ActualSliceComplement

/-- The same actual native model for every first-level orbit chart. -/
abbrev NativeOrbitCommonCoordinates (C K : Type)
    [AddCommGroup C] [Module ℝ C] [AddCommGroup K] [Module ℝ K] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))

variable {C K : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  (S : C →L[ℝ] K)

/-- The actual transverse complement dimension is determined by
the real tangent model K and true acting Lie algebra model C.
This is the rank of the verified split action derivative. -/
theorem native_orbitComplement_finrank (hS : Injective S) :
    Module.finrank ℝ (actualSliceComplement S) = Module.finrank ℝ K - Module.finrank ℝ C := by
  have h := (actualSliceSumEquiv S hS).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at h
  omega

/-- A genuine continuous linear choice of Euclidean coordinates,
with the exact actual complement as its source. -/
def nativeOrbitComplementEuclideanEquiv (hS : Injective S) :
    actualSliceComplement S ≃L[ℝ] NativeOrbitCommonCoordinates C K :=
  (LinearEquiv.ofFinrankEq _ _
    ((native_orbitComplement_finrank S hS).trans finrank_euclideanSpace_fin.symm)).toContinuousLinearEquiv

theorem native_orbitCommon_finrank (hS : Injective S) :
    Module.finrank ℝ (NativeOrbitCommonCoordinates C K) = Module.finrank ℝ (actualSliceComplement S) :=
  (nativeOrbitComplementEuclideanEquiv S hS).toLinearEquiv.finrank_eq.symm

#print axioms native_orbitComplement_finrank
#print axioms native_orbitCommon_finrank
end CannasHarness.Smooth.Ch24ActualOrbitCommonModel

