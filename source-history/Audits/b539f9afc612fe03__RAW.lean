import CannasHarness.HW23ActualBasicExteriorSmoothPullback

/-! Independent exact positive degree statement. The input is an
original honestly invariant homogeneous exterior form with the
literal radian insertion equal to zero. The quotient is the same
actual smooth orbit quotient, and the pullback is the actual derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra
open scoped ContDiff Manifold
open CannasHarness.HW23

theorem original_positive_basic_descent_RAW
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : Circle × M => z.1 • z.2))
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1)
    (n : ℕ) (a : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) (n+1))
    (h : ∀ p, fibreInsert (evalVector (E:=E) (circleOrbitField 𝓘(ℝ,E) M p)) (a.val.val p) = 0) :
    let Q := Quotient (MulAction.orbitRel Circle M)
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    letI := hw23ActualFreeCircleOrbitIsManifold act free
    let π : M → Q := Quotient.mk (MulAction.orbitRel Circle M)
    ∃! b : Sections 𝓘(ℝ,B) Q,
      (∀ q, b ∈ germAlgebra 𝓘(ℝ,B) Q q) ∧
      (∀ q, b q ∈ ⋀[ℝ]^(n+1) (Module.Dual ℝ B)) ∧
      (∀ p, ExteriorAlgebra.map (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) π p).toLinearMap.dualMap
        (b (π p)) = a.val.val p) := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  have hh := (hw23OriginalHorizontal_iff_insert a).mpr h
  obtain ⟨b,hb,uniq⟩ := hw23OriginalPositiveBasicDescends act free a hh
  exact ⟨b,⟨hb.1,hb.2.1,congrFun hb.2.2⟩,
    fun z hz => uniq z ⟨hz.1,hz.2.1,funext hz.2.2⟩⟩

#print axioms original_positive_basic_descent_RAW
