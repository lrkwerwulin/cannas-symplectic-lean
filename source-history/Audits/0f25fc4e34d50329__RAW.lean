import CannasHarness.HW23ActualHaarCartanFiniteArrowConjugacy

/-! The true original homogeneous Cartan arrow, not a proxy
left operator, has the actual finite-quotient-column arrow. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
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

theorem original_Cartan_exact_finite_cochain_arrow_RAW
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n : ℕ)
    (t : equivariant IM M) (ht : t ∈ totalDegree IM M n) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    let h := hw23StockCircle_time_smooth act
    let dt := actualCartanDifferential M h t
    let hd : dt ∈ totalDegree IM M (n+1) := actualCartanDifferential_degree M h ht
    (hw23ActualHaarTotalToFiniteColumns act G free (n+1) ⟨dt,hd⟩).val =
      (hw23ActualFinitePairArrow act G free n (hw23ActualHaarTotalToFiniteColumns act G free n ⟨t,ht⟩)).val := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  exact congrArg Subtype.val (hw23ActualHaarTotalArrow_forward act G free n ⟨t,ht⟩)

theorem actual_finite_arrow_cycles_RAW
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun z : Circle × M => z.1 • z.2))
    (G : SmoothRiemannianMetric E M)
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1) (n : ℕ)
    (t : equivariant IM M) (ht : t ∈ totalDegree IM M n) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    actualCartanDifferential M (hw23StockCircle_time_smooth act) t = 0 ↔
      hw23ActualFinitePairArrow act G free n (hw23ActualHaarTotalToFiniteColumns act G free n ⟨t,ht⟩) = 0 := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  let h := hw23StockCircle_time_smooth act
  let d := hw23ActualOriginalCartanArrow h n
  let em := hw23ActualHaarTotalToFiniteColumns act G free (n+1)
  let x : totalDegree IM M n := ⟨t,ht⟩
  have ea := hw23ActualHaarTotalArrow_forward act G free n x
  change (d x).val=0 ↔ _
  rw [←ea]
  constructor
  · intro hx
    have ex : d x=0 := Subtype.ext hx
    rw [ex,em.map_zero]
  · intro hy
    have e : d x=0 := em.injective (hy.trans em.map_zero.symm)
    exact congrArg Subtype.val e

#print axioms original_Cartan_exact_finite_cochain_arrow_RAW
#print axioms actual_finite_arrow_cycles_RAW
