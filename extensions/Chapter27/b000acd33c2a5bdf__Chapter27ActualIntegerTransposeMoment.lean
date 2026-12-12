import CannasHarness.Chapter27IntegerTorusNativeDifferential
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Smooth.Ch27GeneralConvexity
section Matrix
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The ACTUAL dual integer-matrix pullback A^*; in coordinate dual bases
this is precisely A-transpose. No native differential is supplied. -/
def integerTransposeCovector (A : I → J → ℤ)
    (ell : CircleProductModel I →L[ℝ] ℝ) : CircleProductModel J →L[ℝ] ℝ :=
  ell.comp (integerMatrixCLM A)

theorem actual_matrix_single (A : I → J → ℤ) [DecidableEq I] [DecidableEq J]
    (j : J) (v : EuclideanSpace ℝ (Fin 1)) :
    integerMatrixCLM A (Pi.single j v) = ∑ i, (A i j : ℝ) • Pi.single i v := by
  funext i
  rw [integerMatrixCLM_apply]
  simp [Finset.sum_apply,Pi.single_apply]

/-- Exact coordinate-dual A-transpose formula, including all integer signs.
The common native one-dimensional tangent vector v is arbitrary. -/
theorem actual_transpose_coordinate (A : I → J → ℤ) [DecidableEq I] [DecidableEq J]
    (ell : CircleProductModel I →L[ℝ] ℝ) (j : J) (v : EuclideanSpace ℝ (Fin 1)) :
    integerTransposeCovector A ell (Pi.single j v) =
      ∑ i, (A i j : ℝ) * ell (Pi.single i v) := by
  change ell (integerMatrixCLM A (Pi.single j v)) = _
  rw [actual_matrix_single]
  simp only [map_sum,map_smul,smul_eq_mul]

#print axioms integerTransposeCovector
#print axioms actual_matrix_single
#print axioms actual_transpose_coordinate
end Matrix

section Geometry
variable {I J E M : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Original27.1 proof exercise: actual integer-matrix torus restriction
has the actual moment map A-transpose(mu). BOTH the group map and native
A calibration were constructed. No toric/effectivity/connected-fiber or
supplied infinitesimal compatibility hypothesis occurs. -/
theorem actual_integer_transpose_isMomentMap (A : I → J → ℤ) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
        IsMomentMap (restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)) w
          (fun p => integerTransposeCovector A (μ p)) := by
  letI := standardCircleProductChartedSpace J
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ
  have hn := restricted_isMomentMap ψ (integerTorusHom A) (integerTorusHom_smooth A) w μ hμ
  have hd : restrictionDerivative (D := CircleProductModel I) (D' := CircleProductModel J)
      (integerTorusHom A) = integerMatrixCLM A := actual_integer_torus_derivative A
  have he : restrictedMoment (D' := CircleProductModel J) μ (integerTorusHom A) =
      fun p => integerTransposeCovector A (μ p) := by
    funext p
    exact congrArg (fun L : CircleProductModel J →L[ℝ] CircleProductModel I => (μ p).comp L) hd
  exact he ▸ hn

/-- Actual symplecticity of the constructed integer-matrix action. -/
theorem actual_integer_restriction_symplectic (A : I → J → ℤ) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M) (w : SymplecticForm E M),
      ψ.IsSymplectic w →
        (restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)).IsSymplectic w := by
  letI := standardCircleProductChartedSpace J
  letI := standardCircleProductChartedSpace I
  intro ψ w hψ
  exact restricted_symplectic ψ (integerTorusHom A) (integerTorusHom_smooth A) w hψ

omit [TopologicalSpace M] [Fintype I] in
/-- Exact original affine-kernel fiber identity, NOW with the literal
integer matrix rather than an uncalibrated native derivative. -/
theorem actual_integer_fiber_kernel (A : I → J → ℤ)
    (μ : M → CircleProductModel I →L[ℝ] ℝ) (p₀ : M) :
      (fun p => integerTransposeCovector A (μ p)) ⁻¹' {integerTransposeCovector A (μ p₀)} =
        {p | (μ p - μ p₀).comp (integerMatrixCLM A) = 0} := by
  ext p
  change (μ p).comp (integerMatrixCLM A) = (μ p₀).comp (integerMatrixCLM A) ↔
    (μ p - μ p₀).comp (integerMatrixCLM A) = 0
  rw [ContinuousLinearMap.sub_comp]
  exact sub_eq_zero.symm

#print axioms actual_integer_transpose_isMomentMap
#print axioms actual_integer_restriction_symplectic
#print axioms actual_integer_fiber_kernel
end Geometry
end CannasHarness.Smooth.Ch27IntegerSubtorus
