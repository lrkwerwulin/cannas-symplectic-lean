import CannasHarness.Chapter27ActualIntegerTransposeMoment
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch27IntegerRaw
open Ch27IntegerSubtorus Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold

theorem raw_lie_multiplication (u v : EuclideanSpace ℝ (Fin 1)) :
    (show EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (fun z : Circle × Circle => z.1*z.2) (1,1)) (u,v) = u+v :=
  actual_mul_identity_derivative u v

theorem raw_actual_signed_power (k : ℤ) :
    (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z^k) 1) =
        (k : ℝ) • (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡 1) (𝓡 1) (id : Circle → Circle) 1) :=
  actual_integer_power_derivative_at_unit id contMDiff_id 1 rfl k

section Matrix
variable {I J : Type*} [Fintype I] [Fintype J]

theorem raw_integer_hom_mul (A : I → J → ℤ) (z w : J → Circle) :
    integerTorusHom A (z*w) = integerTorusHom A z * integerTorusHom A w :=
  (integerTorusHom A).map_mul z w

theorem raw_integer_hom_one (A : I → J → ℤ) : integerTorusHom A 1 = 1 :=
  (integerTorusHom A).map_one

theorem raw_integer_hom_smooth (A : I → J → ℤ) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I
    ContMDiff 𝓘(ℝ,CircleProductModel J) 𝓘(ℝ,CircleProductModel I) ∞ (integerTorusHom A) :=
  integerTorusHom_smooth A

theorem raw_stock_projection_jet (j : J) (z : J → Circle) :
    letI := standardCircleProductChartedSpace J
    (show CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ,CircleProductModel J) (𝓡 1) (fun q : J → Circle => q j) z) =
        ContinuousLinearMap.proj j := actual_circle_product_eval_derivative J j z

theorem raw_literal_integer_coordinate_jet (A : I → J → ℤ) (i : I) :
    letI := standardCircleProductChartedSpace J
    (show CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ,CircleProductModel J) (𝓡 1) (fun z : J → Circle => integerTorusHom A z i) 1) =
      ∑ j, (A i j : ℝ) • (ContinuousLinearMap.proj j : CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  actual_integer_coordinate_derivative A i

theorem raw_full_A_native_jet (A : I → J → ℤ) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I
    (show CircleProductModel J →L[ℝ] CircleProductModel I from
      mfderiv 𝓘(ℝ,CircleProductModel J) 𝓘(ℝ,CircleProductModel I) (integerTorusHom A) 1) =
        integerMatrixCLM A := actual_integer_torus_derivative A

theorem raw_actual_transpose_coordinates [DecidableEq I] [DecidableEq J]
    (A : I → J → ℤ) (ell : CircleProductModel I →L[ℝ] ℝ) (j : J) (v : EuclideanSpace ℝ (Fin 1)) :
    integerTransposeCovector A ell (Pi.single j v) = ∑ i, (A i j : ℝ) * ell (Pi.single i v) :=
  actual_transpose_coordinate A ell j v
end Matrix

def negativeExample : Fin 2 → Fin 1 → ℤ := fun i _j => if i=0 then -2 else 3

theorem raw_signed_example_native_jet (X : CircleProductModel (Fin 1)) :
    letI := standardCircleProductChartedSpace (Fin 1)
    letI := standardCircleProductChartedSpace (Fin 2)
    let L : CircleProductModel (Fin 1) →L[ℝ] CircleProductModel (Fin 2) :=
      mfderiv 𝓘(ℝ,CircleProductModel (Fin 1)) 𝓘(ℝ,CircleProductModel (Fin 2))
        (integerTorusHom negativeExample) 1
    L X 0 = (-2 : ℝ) • X 0 ∧ L X 1 = (3 : ℝ) • X 0 := by
  letI := standardCircleProductChartedSpace (Fin 1)
  letI := standardCircleProductChartedSpace (Fin 2)
  have h := actual_integer_torus_derivative negativeExample
  constructor
  · have hh := congrArg (fun L : CircleProductModel (Fin 1) →L[ℝ] CircleProductModel (Fin 2) => L X 0) h
    exact hh.trans (by simp [integerMatrixCLM_apply,negativeExample])
  · have hh := congrArg (fun L : CircleProductModel (Fin 1) →L[ℝ] CircleProductModel (Fin 2) => L X 1) h
    exact hh.trans (by simp [integerMatrixCLM_apply,negativeExample])

theorem raw_signed_example_transpose (ell : CircleProductModel (Fin 2) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 1)) :
    integerTransposeCovector negativeExample ell (Pi.single 0 v) =
      (-2 : ℝ) * ell (Pi.single 0 v) + 3 * ell (Pi.single 1 v) := by
  have h := actual_transpose_coordinate negativeExample ell 0 v
  simpa [negativeExample,Fin.sum_univ_two] using h

section Geometry
variable {I J E M : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw_original_moment (A : I → J → ℤ) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ), IsMomentMap ψ w μ →
      IsMomentMap (restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)) w
        (fun p => integerTransposeCovector A (μ p)) := actual_integer_transpose_isMomentMap A

theorem raw_original_symplectic (A : I → J → ℤ) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M) (w : SymplecticForm E M),
      ψ.IsSymplectic w → (restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)).IsSymplectic w :=
  actual_integer_restriction_symplectic A

omit [TopologicalSpace M] [Fintype I] in
theorem raw_literal_kernel (A : I → J → ℤ) (μ : M → CircleProductModel I →L[ℝ] ℝ) (p₀ : M) :
    (fun p => integerTransposeCovector A (μ p)) ⁻¹' {integerTransposeCovector A (μ p₀)} =
      {p | (μ p - μ p₀).comp (integerMatrixCLM A) = 0} := actual_integer_fiber_kernel A μ p₀

theorem raw_all_original_data (A : I → J → ℤ) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      ψ.IsSymplectic w → IsMomentMap ψ w μ →
      (restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)).IsSymplectic w ∧
      IsMomentMap (restrictedAction ψ (integerTorusHom A) (integerTorusHom_smooth A)) w
        (fun p => integerTransposeCovector A (μ p)) := by
  letI := standardCircleProductChartedSpace J
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hψ hμ
  exact ⟨actual_integer_restriction_symplectic A ψ w hψ,actual_integer_transpose_isMomentMap A ψ w μ hμ⟩
end Geometry

theorem raw_lie_dimensions (m n : ℕ) :
    Module.finrank ℝ (CircleProductModel (Fin m)) = m ∧
      Module.finrank ℝ (CircleProductModel (Fin n)) = n := by simp [CircleProductModel,Module.finrank_pi_fintype]

#print axioms raw_lie_multiplication
#print axioms raw_actual_signed_power
#print axioms raw_integer_hom_mul
#print axioms raw_integer_hom_one
#print axioms raw_integer_hom_smooth
#print axioms raw_stock_projection_jet
#print axioms raw_literal_integer_coordinate_jet
#print axioms raw_full_A_native_jet
#print axioms raw_actual_transpose_coordinates
#print axioms raw_signed_example_native_jet
#print axioms raw_signed_example_transpose
#print axioms raw_original_moment
#print axioms raw_original_symplectic
#print axioms raw_literal_kernel
#print axioms raw_all_original_data
#print axioms raw_lie_dimensions
end CannasHarness.Smooth.Ch27IntegerRaw
