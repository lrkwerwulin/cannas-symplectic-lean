import CannasHarness.Chapter28ActualBookVertexExposingCircleFiber

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Set Topology
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualBookPrimitiveOpenConePeriod
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive

theorem raw_actual_vertex_subgroup_minimum_level_is_original_vector_fiber {n : ℕ} {M : Type*}
    (hn : 0 < n) (μ : M → (Fin n → ℝ) →L[ℝ] ℝ) (v : (Fin n → ℝ) →L[ℝ] ℝ)
    (hv : v ∈ originalRangeExtremePoints (range μ))
    (A : Set ((Fin n → ℝ) →L[ℝ] ℝ)) (hA : A.Finite) (hP : range μ = convexHull ℝ A) :
    ∃ z : Fin n → ℤ,
      IsClosedEmbedding (actualBookUnitCircleAlong z) ∧ z ≠ 0 ∧
      (∀ t : ℝ, actualBookUnitTimeParameter n (t • actualBookIntegralLieEmbedding n z) = 1 ↔
        ∃ k : ℤ, (k : ℝ) = t) ∧
      {q | μ q (actualBookIntegralLieEmbedding n z) =
        v (actualBookIntegralLieEmbedding n z)} = μ ⁻¹' {v} ∧
      ∀ q, v (actualBookIntegralLieEmbedding n z) ≤ μ q (actualBookIntegralLieEmbedding n z) := by
  obtain ⟨p,hp⟩ := hv.1
  have hE : μ p ∈ originalRangeExtremePoints (range μ) := hp.symm ▸ hv
  obtain ⟨z,_,_,_,h0,_,hClosed,hPeriod,hMin,hFib,_⟩ :=
    actualBookFiniteVertex_primitive_exposing_circle_same_minimum_fiber hn μ p hE A hA hP
  refine ⟨z,hClosed,h0,hPeriod,?_ ,fun q ↦ ?_⟩
  · rw [← hp]
    exact hFib
  · rw [← hp]
    exact hMin (mem_univ q)

private def testPrimitiveRay : Fin 2 → ℤ :=
  fun i ↦ if i = 0 then 2 else -3

private def testPrimitiveReadout : Fin 2 → ℤ := fun _ ↦ -1

private theorem testPrimitiveDot : testPrimitiveReadout ⬝ᵥ testPrimitiveRay = 1 := by
  norm_num [dotProduct,Fin.sum_univ_two,testPrimitiveRay,testPrimitiveReadout]

theorem raw_literal_mixed_sign_primitive_phase_has_no_third_period :
    actualBookUnitTimeParameter 2 ((1/3 : ℝ) • actualBookIntegralLieEmbedding 2 testPrimitiveRay) ≠ 1 := by
  intro h
  obtain ⟨k,hk⟩ := (actualBookPrimitiveIntegerDirection_literal_return
    testPrimitiveRay testPrimitiveReadout testPrimitiveDot _).mp h
  have h3 : (3 : ℝ) * (k : ℝ) = 1 := by linarith only [hk]
  have h3' : (3 : ℤ) * k = 1 := by exact_mod_cast h3
  omega

theorem raw_literal_mixed_sign_primitive_phase_actual_integer_return :
    actualBookUnitTimeParameter 2 ((-2 : ℝ) • actualBookIntegralLieEmbedding 2 testPrimitiveRay) = 1 := by
  apply (actualBookPrimitiveIntegerDirection_literal_return
    testPrimitiveRay testPrimitiveReadout testPrimitiveDot _).mpr
  exact ⟨-2,by norm_num⟩

theorem raw_zero_rank_has_no_nonzero_integral_circle_direction (z : Fin 0 → ℤ) : z = 0 :=
  funext (fun i ↦ Fin.elim0 i)

#print axioms raw_actual_vertex_subgroup_minimum_level_is_original_vector_fiber
#print axioms raw_literal_mixed_sign_primitive_phase_has_no_third_period
#print axioms raw_literal_mixed_sign_primitive_phase_actual_integer_return
#print axioms raw_zero_rank_has_no_nonzero_integral_circle_direction
