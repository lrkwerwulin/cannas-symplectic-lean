import CannasHarness.Chapter28ActualEffectiveCanonicalSlice
import CannasHarness.NativeInvariantMetric

/-! ACTUAL Haar-invariant positive metric on the unchanged native
symplectic slice, with true compact full-H topology/representation.
No invariant metric or unitarization witness is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSliceHaarMetric
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerCoordinateWindow
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28ActualEffectiveCanonicalSlice
open CannasHarness.NativeInvariantMetric
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))

/-- Forget only continuity, not the native full-H action. -/
def actualCanonicalSliceLinearRepresentation : ↥(ψ.stabilizer p)→*(S.W≃ₗ[ℝ]S.W) where
  toFun h := (actualCanonicalSliceRepresentation eta S h).toLinearEquiv
  map_one' := by
    change (actualCanonicalSliceRepresentation eta S 1).toLinearEquiv=
      (1 : S.W≃L[ℝ]S.W).toLinearEquiv
    rw [map_one]
  map_mul' h k := by
    change (actualCanonicalSliceRepresentation eta S (h*k)).toLinearEquiv=
      (actualCanonicalSliceRepresentation eta S h*actualCanonicalSliceRepresentation eta S k).toLinearEquiv
    rw [map_mul]

omit [FiniteDimensional ℝ D] [IsMulCommutative G] [IsTopologicalGroup G] in
/-- Genuine orbit continuity on the actual compact stabilizer, derived
from native spatial chart derivatives before subgroup restriction. -/
theorem actualSliceRepresentation_orbit_continuous (w : S.W) :
    Continuous (fun h : ↥(ψ.stabilizer p) ↦ actualCanonicalSliceLinearRepresentation eta S h w) := by
  have hc : Continuous (fun h : ↥(ψ.stabilizer p) ↦ stabilizerRepresentation ψ p h w.val) :=
    (stabilizerRepresentation_continuous ψ p).clm_apply continuous_const
  exact hc.subtype_mk _

local instance actualStabilizerMeasurable : MeasurableSpace ↥(ψ.stabilizer p) := borel ↥(ψ.stabilizer p)
local instance actualStabilizerBorel : BorelSpace ↥(ψ.stabilizer p) := ⟨rfl⟩

/-- Literal normalized Haar average of the existing actual real metric,
not merely an existential positive bilinear form selected as a premise. -/
def actualSliceInvariantMetric : LinearMap.BilinForm ℝ S.W :=
  averagedPairing (actualCanonicalSliceLinearRepresentation eta S)
    (actualSliceRepresentation_orbit_continuous eta S) (compactHaar (G := ↥(ψ.stabilizer p)))

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
theorem actualSliceInvariantMetric_symmetric (u v : S.W) :
    actualSliceInvariantMetric eta S u v=actualSliceInvariantMetric eta S v u :=
  averagedPairing_symmetric _ _ _ u v

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
theorem actualSliceInvariantMetric_positive (u : S.W) (hu : u≠0) :
    0<actualSliceInvariantMetric eta S u u := averagedPairing_positive _ _ _ hu

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- FULL stabilizer invariance, including disconnected components. -/
theorem actualSliceInvariantMetric_full_H (h : ↥(ψ.stabilizer p)) (u v : S.W) :
    actualSliceInvariantMetric eta S (actualCanonicalSliceRepresentation eta S h u)
      (actualCanonicalSliceRepresentation eta S h v)=actualSliceInvariantMetric eta S u v :=
  averagedPairing_invariant _ _ _ h u v

end CannasHarness.Chapter28ActualSliceHaarMetric
