import CannasHarness.HW23ActualHaarInvariantSplit

/-! Check the actual differential of the literal quotient and the
actual Haar covector in the reconstruction, not only names for the
original geometric objects. Test the positive and zero degrees. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Set Topology Manifold ExteriorAlgebra
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
open CannasHarness.HW23

theorem actual_Haar_split_literal_positive_and_zero_RAW
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n : ℕ)
    (a : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) (n+1))
    (a₀ : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) 0) :
    let Q := Quotient (MulAction.orbitRel Circle M)
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    let π : M → Q := Quotient.mk (MulAction.orbitRel Circle M)
    let d (p : M) := (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) π p).toLinearMap
    (∃! c : HW23ActualBasePure act free (n+1) × HW23ActualBasePure act free n,
      ∀ p, a.val.val p =
        ExteriorAlgebra.map (d p).dualMap (c.1.val (π p)) +
          ι ℝ (hw23NormalizedMetricCovector (hw23CircleHaarMetric act G) p) *
          ExteriorAlgebra.map (d p).dualMap (c.2.val (π p))) ∧
    (∃! c : HW23ActualBasePure act free 0,
      ∀ p, a₀.val.val p = ExteriorAlgebra.map (d p).dualMap (c.val (π p))) := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  constructor
  · obtain ⟨c,hc,uniq⟩ := hw23ActualHaarSplit_positive_unique act G free a
    refine ⟨c,fun p => congrArg (fun v : invariantForms 𝓘(ℝ,E) M => v.val p) hc,?_⟩
    intro b hb
    apply uniq b
    apply Subtype.ext
    exact funext hb
  · obtain ⟨c,hc,uniq⟩ := hw23ActualHaarSplit_zero_unique act free a₀
    refine ⟨c,fun p => congrArg (fun v : invariantForms 𝓘(ℝ,E) M => v.val p) hc,?_⟩
    intro b hb
    apply uniq b
    apply Subtype.ext
    exact funext hb

#print axioms actual_Haar_split_literal_positive_and_zero_RAW
