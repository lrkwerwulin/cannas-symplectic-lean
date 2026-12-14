import CannasHarness.HW23ActualHaarCurvatureOnQuotient

/-! Test the same original radian, Haar one-form, differential, free
circle quotient and closed curvature, without assuming a connection
or a curvature existence theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
noncomputable section
open Set Topology Manifold ExteriorAlgebra
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
open CannasHarness.HW23

theorem actual_free_circle_Haar_connection_and_closed_curvature_RAW
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) :
    let Q := Quotient (MulAction.orbitRel Circle M)
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    letI := hw23ActualFreeCircleOrbitIsManifold act free
    let π : M → Q := Quotient.mk (MulAction.orbitRel Circle M)
    ∃ θ : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) 1,
      (∀ p, θ.val.val p = ι ℝ (hw23NormalizedMetricCovector (hw23CircleHaarMetric act G) p)) ∧
      actualCartanContraction M (hw23StockCircle_time_smooth act) θ.val = 1 ∧
      ∃ β : Sections 𝓘(ℝ,B) Q,
        (∀ q, β ∈ germAlgebra 𝓘(ℝ,B) Q q) ∧
        (∀ q, β q ∈ ⋀[ℝ]^2 (Module.Dual ℝ B)) ∧ nativeExteriorDerivative Q 2 β = 0 ∧
        hw23ActualExteriorPullback (E:=E) (F:=B) π β = nativeExteriorDerivative M 1 θ.val.val := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  exact ⟨hw23ActualHaarNativeOne act G free,hw23ActualHaarNativeOne_apply act G free,
    hw23ActualHaarNativeOne_insert act G free,
    hw23ActualHaarCurvature act G free,hw23ActualHaarCurvature_germ act G free,
    hw23ActualHaarCurvature_degree act G free,hw23ActualHaarCurvature_closed act G free,
    hw23ActualHaarCurvature_pullback_eq_d act G free⟩

#print axioms actual_free_circle_Haar_connection_and_closed_curvature_RAW
