import CannasHarness.Chapter28ActualSliceHaarMetric
import CannasHarness.Chapter28NativePolarEquivariance

/-! A genuinely CONSTRUCTED full-stabilizer invariant compatible complex
operator on the ORIGINAL symplectic slice, using its ACTUAL Haar metric
and exact polar factors. No invariant J, unitary character model or
weight basis is input. This is not yet a weight decomposition or cone. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualInvariantSliceComplex
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch13PolarOperatorRoot
open CannasHarness.Smooth.Ch13FixedPolar
open CannasHarness.Smooth.Ch13PolarRootAlgebra
open CannasHarness.Smooth.Ch13VariableMetricPolar
open CannasHarness.Smooth.Ch13PairingOperator
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28ActualEffectiveCanonicalSlice
open CannasHarness.Chapter28ActualSliceHaarMetric
open CannasHarness.Chapter28NativePolarEquivariance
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

/-- The literal ORIGINAL two-form restricted to the actual slice. -/
def actualSliceForm : LinearMap.BilinForm ℝ S.W := (originalFormBilinear eta.form p).restrict S.W

/-- Actual finite-dimensional Riesz operator of the constructed Haar metric. -/
def actualSliceMetricOperator : Op S.W := operatorOfBilinear (actualSliceInvariantMetric eta S)

/-- Actual finite-dimensional Riesz operator of the original slice form. -/
def actualSliceFormOperator : Op S.W := operatorOfBilinear (actualSliceForm eta S)

/-- No root, complex operator or invariant inner product is supplied. -/
def actualSliceCompatibleJ : Op S.W := metricPolarJ (actualSliceMetricOperator eta S) (actualSliceFormOperator eta S)

def actualSlicePositiveFactor : Op S.W := metricPolarP (actualSliceMetricOperator eta S) (actualSliceFormOperator eta S)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
theorem actualSliceForm_alt : (actualSliceForm eta S).IsAlt := by
  intro u
  exact originalFormBilinear_isAlt eta.form p u.val

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
theorem actualSliceMetricOperator_positive : SymmetricPositive (actualSliceMetricOperator eta S) :=
  operatorOfBilinear_positive _ (actualSliceInvariantMetric_symmetric eta S) (actualSliceInvariantMetric_positive eta S)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
theorem actualSliceFormOperator_skew : SkewOp (actualSliceFormOperator eta S) := by
  intro u v
  change inner ℝ (operatorOfBilinear (actualSliceForm eta S) u) v=
    -inner ℝ u (operatorOfBilinear (actualSliceForm eta S) v)
  rw [operatorOfBilinear_pair]
  have hSwap : inner ℝ u (operatorOfBilinear (actualSliceForm eta S) v)=
      inner ℝ (operatorOfBilinear (actualSliceForm eta S) v) u := real_inner_comm _ _
  rw [hSwap,operatorOfBilinear_pair]
  exact ((actualSliceForm_alt eta S).neg_eq v u).symm

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
theorem actualSliceFormOperator_injective : Function.Injective (actualSliceFormOperator eta S) :=
  operatorOfBilinear_injective _ S.slice_nondegenerate.1

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- This is the ACTUAL polar J squared, not an assumed almost-complex structure. -/
theorem actualSliceCompatibleJ_square (u : S.W) :
    actualSliceCompatibleJ eta S (actualSliceCompatibleJ eta S u)= -u :=
  (metricPolar_spec _ _ (actualSliceMetricOperator_positive eta S)
    (actualSliceFormOperator_skew eta S) (actualSliceFormOperator_injective eta S)).1 u

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- Exact original-form pairing with the actual positive factor. -/
theorem actualSliceCompatibleJ_positive_pair (u v : S.W) :
    actualSliceForm eta S u (actualSliceCompatibleJ eta S v)=
      actualSliceInvariantMetric eta S (actualSlicePositiveFactor eta S u) v := by
  have h := (metricPolar_spec _ _ (actualSliceMetricOperator_positive eta S)
    (actualSliceFormOperator_skew eta S) (actualSliceFormOperator_injective eta S)).2.2.2.2.2 u v
  exact (operatorOfBilinear_pair _ u (actualSliceCompatibleJ eta S v)).symm.trans
    (h.trans (operatorOfBilinear_pair _ (actualSlicePositiveFactor eta S u) v))

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
theorem actualSliceCompatibleJ_compatible_symmetric (u v : S.W) :
    actualSliceForm eta S u (actualSliceCompatibleJ eta S v)=
      actualSliceForm eta S v (actualSliceCompatibleJ eta S u) := by
  have h := (metricPolar_spec _ _ (actualSliceMetricOperator_positive eta S)
    (actualSliceFormOperator_skew eta S) (actualSliceFormOperator_injective eta S)).2.2.1 u v
  have hs : actualSliceInvariantMetric eta S (actualSlicePositiveFactor eta S u) v=
      actualSliceInvariantMetric eta S u (actualSlicePositiveFactor eta S v) :=
    (operatorOfBilinear_pair _ _ _).symm.trans (h.trans (operatorOfBilinear_pair _ _ _))
  exact (actualSliceCompatibleJ_positive_pair eta S u v).trans
    (hs.trans ((actualSliceInvariantMetric_symmetric eta S u (actualSlicePositiveFactor eta S v)).trans
      (actualSliceCompatibleJ_positive_pair eta S v u).symm))

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
theorem actualSliceCompatibleJ_compatible_positive (u : S.W) (hu : u≠0) :
    0<actualSliceForm eta S u (actualSliceCompatibleJ eta S u) := by
  have h := (metricPolar_spec _ _ (actualSliceMetricOperator_positive eta S)
    (actualSliceFormOperator_skew eta S) (actualSliceFormOperator_injective eta S)).2.2.2.1 u hu
  have hPos : 0<actualSliceInvariantMetric eta S (actualSlicePositiveFactor eta S u) u :=
    lt_of_lt_of_eq h (operatorOfBilinear_pair _ _ _)
  exact lt_of_lt_of_eq hPos (actualSliceCompatibleJ_positive_pair eta S u u).symm

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
theorem actualSliceCompatibleJ_preserves_form (u v : S.W) :
    actualSliceForm eta S (actualSliceCompatibleJ eta S u) (actualSliceCompatibleJ eta S v)=actualSliceForm eta S u v := by
  rw [actualSliceCompatibleJ_compatible_symmetric eta S (actualSliceCompatibleJ eta S u) v,
    actualSliceCompatibleJ_square]
  rw [map_neg]
  exact (actualSliceForm_alt eta S).neg_eq v u

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
include hPres in
/-- Genuine full-H commutation follows from actual Haar-metric and
original symplectic preservation plus polar uniqueness. No assumed J
invariance or diagonal character realization is used. -/
theorem actualSliceCompatibleJ_full_H (h : ↥(ψ.stabilizer p)) (u : S.W) :
    actualCanonicalSliceRepresentation eta S h (actualSliceCompatibleJ eta S u)=
      actualSliceCompatibleJ eta S (actualCanonicalSliceRepresentation eta S h u) := by
  let e := actualCanonicalSliceRepresentation eta S h
  have hMetric (v w : S.W) : metricPair (actualSliceMetricOperator eta S) (e v) (e w)=
      metricPair (actualSliceMetricOperator eta S) v w :=
    (operatorOfBilinear_pair _ _ _).trans
      ((actualSliceInvariantMetric_full_H eta S h v w).trans (operatorOfBilinear_pair _ _ _).symm)
  have hForm (v w : S.W) : inner ℝ (actualSliceFormOperator eta S (e v)) (e w)=
      inner ℝ (actualSliceFormOperator eta S v) w := by
    have hB := originalPointPreservation (p := p) eta hPres h.val v.val w.val
    rw [h.property] at hB
    have hb : actualSliceForm eta S (e v) (e w)=actualSliceForm eta S v w := hB
    exact (operatorOfBilinear_pair _ _ _).trans (hb.trans (operatorOfBilinear_pair _ _ _).symm)
  exact (native_metric_polar_conjugation _ _ (actualSliceMetricOperator_positive eta S)
    (actualSliceFormOperator_skew eta S) (actualSliceFormOperator_injective eta S) e hMetric hForm).1 u

end CannasHarness.Chapter28ActualInvariantSliceComplex
