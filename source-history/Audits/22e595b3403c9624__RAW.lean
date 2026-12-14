import CannasHarness.HW23ActualHaarCartanMonomials

/-! Audit the true Cartan polynomial monomial formula against the
actual Haar curvature, original indeterminate and radian generator. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Topology Manifold ExteriorAlgebra Polynomial
open scoped ContDiff Manifold TensorProduct
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
open CannasHarness.HW23

theorem actual_native_Cartan_Haar_curvature_minus_X_RAW
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n : ℕ)
    (a : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) (n+1)) (P : Polynomial ℂ) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    let c := hw23ActualHaarSplitPair act G free a
    let θ := (hw23ActualHaarNativeOne act G free).val
    let β := (hw23ActualBasicExteriorPullback act free (hw23ActualHaarCurvature act G free)
      (hw23ActualHaarCurvature_germ act G free) (hw23ActualHaarCurvature_degree act G free)).val
    let A' := (hw23ActualBasePure_pull act free (hw23ActualBasePure_d act free c.1)).val
    let B := (hw23ActualBasePure_pull act free c.2).val
    let B' := (hw23ActualBasePure_pull act free (hw23ActualBasePure_d act free c.2)).val
    actualCartanDifferential M (hw23StockCircle_time_smooth act) (a.val ⊗ₜ[ℝ] P) =
      A' ⊗ₜ[ℝ] P + ((β ⊗ₜ[ℝ] (1 : Polynomial ℂ) -
        (1 : invariantForms 𝓘(ℝ,E) M) ⊗ₜ[ℝ] (Polynomial.X : Polynomial ℂ)) *
        (B ⊗ₜ[ℝ] P) - (θ * B') ⊗ₜ[ℝ] P) := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  exact hw23ActualHaarCartan_split_monomial act G free a P

#print axioms actual_native_Cartan_Haar_curvature_minus_X_RAW
