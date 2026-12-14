import CannasHarness.HW23NativeCrossExteriorPullbackD
import CannasHarness.HW23ActualFreeCirclePrincipalAtlas

/-! The source and target of the actual naturality formula are the
original manifold and its literal smooth free-circle orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
noncomputable section
open ExteriorAlgebra Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.HW23

theorem actual_free_circle_quotient_exterior_d_naturality_RAW
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : Circle × M => z.1 • z.2))
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n : ℕ) :
    let Q := Quotient (MulAction.orbitRel Circle M)
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    letI := hw23ActualFreeCircleOrbitIsManifold act free
    ∀ b : Sections 𝓘(ℝ,B) Q, (∀ y, b ∈ germAlgebra 𝓘(ℝ,B) Q y) →
      let π : M → Q := Quotient.mk (MulAction.orbitRel Circle M)
      nativeExteriorDerivative M n (hw23ActualExteriorPullback (E:=E) (F:=B) π b) =
        hw23ActualExteriorPullback (E:=E) (F:=B) π (nativeExteriorDerivative Q n b) := by
  dsimp only
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  intro b hb
  exact hw23NativeExteriorDerivative_truePullback n _
    (hw23ActualCircleOrbitProjectionSmooth act free) b hb

#print axioms actual_free_circle_quotient_exterior_d_naturality_RAW
