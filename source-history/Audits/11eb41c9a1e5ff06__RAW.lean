import CannasHarness.HW23ActualHaarComplexifiedBlockArrow

/-! Independent original tensor audit: two complex-valued quotient
coefficients, their literal reconstruction, and true complex scalars. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Topology Manifold ExteriorAlgebra Polynomial
open scoped ContDiff Manifold TensorProduct
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
open CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))

theorem actual_complex_Haar_coefficients_unique_RAW
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n j : ℕ)
    (t : equivariant IM M)
    (ht : letI : ContinuousSMul Circle M := ⟨act.continuous⟩
      t ∈ hw23ActualHaarCoordBlock act G free (n+1+2*j) j) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    ∃! c : ((hw23ActualBaseHomogeneous act free (n+1) × hw23ActualBaseHomogeneous act free (n+1)) ×
      (hw23ActualBaseHomogeneous act free n × hw23ActualBaseHomogeneous act free n)),
      t = (hw23ActualHaarBaseMonomial act free c.1.1 j 1 +
        hw23ActualHaarVerticalMonomial act G free c.2.1 j 1) +
        (hw23ActualHaarBaseMonomial act free c.1.2 j Complex.I +
        hw23ActualHaarVerticalMonomial act G free c.2.2 j Complex.I) := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  let e := hw23ActualHaarBlockComplexifiedPositive act G free n j
  let x : hw23ActualHaarCoordBlock act G free (n+1+2*j) j := ⟨t,ht⟩
  refine ⟨e x,hw23ActualHaarBlockComplexifiedPositive_reconstruct act G free n j x,?_⟩
  intro b hb
  have h := hw23ActualHaarBlockComplexifiedPositive_reconstruct act G free n j (e.symm b)
  change (e.symm b).val = (hw23ActualHaarBaseMonomial act free (e (e.symm b)).1.1 j 1 +
    hw23ActualHaarVerticalMonomial act G free (e (e.symm b)).2.1 j 1) +
    (hw23ActualHaarBaseMonomial act free (e (e.symm b)).1.2 j Complex.I +
    hw23ActualHaarVerticalMonomial act G free (e (e.symm b)).2.2 j Complex.I) at h
  rw [e.apply_symm_apply] at h
  have k : e.symm b = x := Subtype.ext (h.trans hb.symm)
  exact (e.apply_symm_apply b).symm.trans (congrArg e k)

theorem actual_complex_Haar_pair_d_beta_RAW
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n j : ℕ)
    (t : equivariant IM M)
    (ht : letI : ContinuousSMul Circle M := ⟨act.continuous⟩
      t ∈ hw23ActualHaarCoordBlock act G free (n+1+2*j) j) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    let c := hw23ActualHaarBlockComplexifiedPositive act G free n j ⟨t,ht⟩
    let β := hw23ActualHaarBaseCurvature act G free
    actualCartanDifferential M (hw23StockCircle_time_smooth act) t =
      hw23ActualHaarComplexHorizontal act free j
        (hw23ActualBasePure_d act free c.1.1,hw23ActualBasePure_d act free c.1.2) +
      hw23ActualHaarComplexHorizontal act free j
        (hw23ActualBasePure_wedge act free β c.2.1,hw23ActualBasePure_wedge act free β c.2.2) -
      hw23ActualHaarComplexVertical act G free j
        (hw23ActualBasePure_d act free c.2.1,hw23ActualBasePure_d act free c.2.2) -
      hw23ActualHaarComplexHorizontal act free (j+1) c.2 := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  exact hw23ActualHaarComplexBlock_d_beta_minusX act G free n j ⟨t,ht⟩

#print axioms actual_complex_Haar_coefficients_unique_RAW
#print axioms actual_complex_Haar_pair_d_beta_RAW
