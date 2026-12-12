import CannasHarness.Chapter27LatticePairingBaire
import CannasHarness.Chapter27ActualIntegerPivotNativeCalibration
import CannasHarness.Chapter27OriginalCircleFiniteCriticalValues
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch27ActualLatticeCensor
open Ch27ActualIntegerLine Ch27IntegerSubtorus Ch27GeneralConvexity
open Ch27OriginalCriticalValues Ch27MorseGenerator
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual one-column integer matrix for the corresponding coordinate circle. -/
def integerCircleColumn (k : I → ℤ) : I → Fin 1 → ℤ := fun i _ => k i

/-- Coordinate-one on the actual native finite product with one factor. -/
def actualOneCircleVector : CircleProductModel (Fin 1) :=
  Pi.single 0 circleCoordinateOne

theorem actualOneCircleVector_ne_zero : actualOneCircleVector≠0 := by
  intro hz
  have h := congrArg (fun v : CircleProductModel (Fin 1) => v 0 (0 : Fin 1)) hz
  simp [actualOneCircleVector,circleCoordinateOne] at h

theorem actualOneCircleModel_finrank : Module.finrank ℝ (CircleProductModel (Fin 1))=1 := by
  simp [CircleProductModel,Module.finrank_pi_fintype]

/-- The literal vector of the original native product, in exactly the
normalization of the already-constructed actual monomial circle map. -/
def originalNativeIntegerGenerator (k : I → ℤ) : CircleProductModel I :=
  fun i => (k i : ℝ) • circleCoordinateOne

omit [Fintype I] [DecidableEq I] in
theorem actual_integer_circle_matrix_on_one (k : I → ℤ) :
    integerMatrixCLM (integerCircleColumn k) actualOneCircleVector =
      originalNativeIntegerGenerator k := by
  funext i
  rw [integerMatrixCLM_apply,Fin.sum_univ_one]
  simp [integerCircleColumn,actualOneCircleVector,originalNativeIntegerGenerator]

/-- Genuine ORIGINAL integer pairing, not an uncalibrated dual coordinate. -/
theorem integer_pairing_is_original_native_evaluation (k : I → ℤ)
    (ℓ : CircleProductModel I →L[ℝ] ℝ) :
    integerCovectorPairing k (nativeCircleDualCoordinates ℓ) = ℓ (originalNativeIntegerGenerator k) := by
  rw [← actual_integer_circle_matrix_on_one]
  change integerCovectorPairing k (nativeCircleDualCoordinates ℓ) =
    integerTransposeCovector (integerCircleColumn k) ℓ actualOneCircleVector
  rw [integerCovectorPairing_apply]
  simpa [actualOneCircleVector,integerCircleColumn] using
    (actual_transpose_coordinate (integerCircleColumn k) ℓ 0 circleCoordinateOne).symm

def originalIntegerCircleHeight {M : Type*} (μ : M → CircleProductModel I →L[ℝ] ℝ)
    (k : I → ℤ) (p : M) : ℝ :=
  integerCovectorPairing k (nativeCircleDualCoordinates (μ p))

theorem actual_integer_restriction_height_eq {M : Type*} (μ : M → CircleProductModel I →L[ℝ] ℝ)
    (k : I → ℤ) :
    (fun p => integerTransposeCovector (integerCircleColumn k) (μ p) actualOneCircleVector) =
      originalIntegerCircleHeight μ k := by
  funext p
  change (μ p) (integerMatrixCLM (integerCircleColumn k) actualOneCircleVector) =
    originalIntegerCircleHeight μ k p
  rw [actual_integer_circle_matrix_on_one,originalIntegerCircleHeight,
    integer_pairing_is_original_native_evaluation]

variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual critical values of the actual original lattice scalar component. -/
def originalLatticeCriticalValues (μ : M → CircleProductModel I →L[ℝ] ℝ)
    (k : I → ℤ) : Set ℝ :=
  originalIntegerCircleHeight μ k ''
    {p : M | mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ k) p = 0}

/-- Native integer-circle restriction supplies genuine finiteness of
every scalar critical-value set. No supplied Morse property or finite
list, and no assumption that the integer circle parameter is faithful. -/
theorem actual_integer_circle_critical_values_finite [CompactSpace M] [T2Space M]
    (k : I → ℤ) :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → (originalLatticeCriticalValues (E := E) μ k).Finite := by
  letI := standardCircleProductChartedSpace I
  letI := standardCircleProductChartedSpace (Fin 1)
  letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin 1)) ∞ (Fin 1 → Circle) :=
    standardCircleProductLieGroup (Fin 1)
  intro ψ w μ hμ
  let A := integerCircleColumn k
  let ψ₁ := restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)
  let μ₁ := fun p => integerTransposeCovector A (μ p)
  have hμ₁ : IsMomentMap ψ₁ w μ₁ := actual_integer_transpose_isMomentMap A ψ w μ hμ
  have hF := original_circle_critical_values_finite ψ₁ w μ₁ hμ₁
    actualOneCircleModel_finrank actualOneCircleVector actualOneCircleVector_ne_zero
  have hEq : originalLatticeCriticalValues (E := E) μ k =
      originalCircleCriticalValues (E := E) μ₁ actualOneCircleVector := by
    unfold originalLatticeCriticalValues originalCircleCriticalValues momentCriticalSet
    rw [← actual_integer_restriction_height_eq μ k]
    rfl
  exact hEq.symm ▸ hF

omit [CompleteSpace E] in
/-- Original ambient critical point of this actual lattice component
is exactly a point fixed by its actual integer-parametrized circle. -/
theorem original_lattice_critical_iff_actual_integer_circle_fixed (k : I → ℤ) :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ p : M,
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (originalIntegerCircleHeight μ k) p = 0 ↔
        ∀ z : Fin 1 → Circle, ψ.action (integerTorusHom (integerCircleColumn k) z) p = p := by
  letI := standardCircleProductChartedSpace I
  letI := standardCircleProductChartedSpace (Fin 1)
  letI : LieGroup 𝓘(ℝ,CircleProductModel (Fin 1)) ∞ (Fin 1 → Circle) :=
    standardCircleProductLieGroup (Fin 1)
  intro ψ w μ hμ p
  let A := integerCircleColumn k
  let ψ₁ := restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)
  let μ₁ := fun q => integerTransposeCovector A (μ q)
  have hμ₁ : IsMomentMap ψ₁ w μ₁ := actual_integer_transpose_isMomentMap A ψ w μ hμ
  rw [← actual_integer_restriction_height_eq μ k]
  exact Ch27GeneralConvexity.one_dimensional_critical_iff_fixed ψ₁ w μ₁ hμ₁
    actualOneCircleModel_finrank actualOneCircleVector actualOneCircleVector_ne_zero p

#print axioms actualOneCircleVector_ne_zero
#print axioms actualOneCircleModel_finrank
#print axioms integer_pairing_is_original_native_evaluation
#print axioms actual_integer_circle_critical_values_finite
#print axioms original_lattice_critical_iff_actual_integer_circle_fixed
end CannasHarness.Smooth.Ch27ActualLatticeCensor
