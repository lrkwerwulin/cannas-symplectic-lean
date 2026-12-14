import CannasHarness.HW23ActualHaarCartanCoordinateD

/-! The fixed-total-degree decomposition and coordinate arrow, stated on
the original tensor itself and the actual quotient-form/Haar span. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Topology Manifold ExteriorAlgebra Polynomial
open scoped ContDiff Manifold TensorProduct BigOperators
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
open CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)

theorem actual_total_degree_unique_Haar_exponent_coordinates_RAW
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod IM) IM ∞
      (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n : ℕ)
    (t : equivariant IM M) (ht : t ∈ totalDegree IM M n) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    ∃! v : ∀ j : Fin (n+1),
      Submodule.span ℝ (hw23ActualHaarCoordGenerators act G free n j.val),
        (∑ j, (v j).val) = t := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  let e := hw23ActualHaarOriginalCoordinates act G free n
  let a : totalDegree IM M n := ⟨t,ht⟩
  refine ⟨e a,congrArg Subtype.val (e.symm_apply_apply a),?_⟩
  intro b hb
  have h : e.symm b = a := Subtype.ext hb
  exact (e.apply_symm_apply b).symm.trans (congrArg e h)

omit [T2Space M] in
theorem actual_Cartan_nonzero_exponent_arrow_RAW
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod IM) IM ∞
      (fun z : Circle × M => z.1 • z.2))
    (t : equivariant IM M) (j : ℕ) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    let h := hw23StockCircle_time_smooth act
    TensorProduct.map LinearMap.id (hw23RightPolynomialExponent (j+1))
        (actualCartanDifferential M h t) =
      ordinaryTimesOne (actualCartanOrdinary M h)
        (TensorProduct.map LinearMap.id (hw23RightPolynomialExponent (j+1)) t) -
      insertTimesX (actualCartanContraction M h)
        (TensorProduct.map LinearMap.id (hw23RightPolynomialExponent j) t) := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  exact hw23OriginalCartanD_exponent_succ (hw23StockCircle_time_smooth act) t j

#print axioms actual_total_degree_unique_Haar_exponent_coordinates_RAW
#print axioms actual_Cartan_nonzero_exponent_arrow_RAW
