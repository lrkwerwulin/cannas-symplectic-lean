import CannasHarness.Chapter11HoferNativeBishopSameAffineScalarHessianL4

/-! Use the *same* adapted metric, with its actual coordinate and
K-transported coordinate, to assemble a vector fourth power from
the finite coordinate fourth powers. No orthonormal basis or
second norm on the target is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18100000
set_option synthInstance.maxHeartbeats 1090000
noncomputable section
open Set Function Finset
open scoped BigOperators ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

def nativeBishopCRVectorFourthFactor (b : Module.Basis ι ℝ F) : ℝ :=
  2*(nativeBishopCRMetricLower b)^2*Fintype.card ι

def nativeBishopCRVectorFourthScale (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) : ℝ :=
  nativeBishopCRVectorFourthFactor b *
    (∑ i,(‖nativeBishopCRCoord b i‖^4+‖(nativeBishopCRCoord b i).comp K‖^4))

theorem native_bishop_CR_frozen_vector_norm_fourth_le_coordinates
    (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (w : F) :
    ‖w‖^4≤nativeBishopCRVectorFourthFactor b *
      (∑ i,((nativeBishopCRCoord b i w)^4+(((nativeBishopCRCoord b i).comp K) w)^4)) := by
  classical
  let L := nativeBishopCRMetricLower b
  let A : ι→ℝ := fun i=>nativeBishopCRMetricTerm (nativeBishopCRCoord b i) K w
  let E : ι→ℝ := fun i=>(nativeBishopCRCoord b i w)^4+(((nativeBishopCRCoord b i).comp K) w)^4
  let m : ℝ := Fintype.card ι
  have hN : ‖w‖^2≤L*∑ i,A i := (native_bishop_CR_frozen_metric_bounds b K w).1
  have hM : (∑ i,A i)^2≤m*∑ i,(A i)^2 := by
    simpa [m,mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) A (fun _=>(1:ℝ))
  have hE (i : ι) : (A i)^2≤2*E i := by
    let a := (nativeBishopCRCoord b i) w
    let t := (nativeBishopCRCoord b i) (K w)
    change (a^2+t^2)^2≤2*(a^4+t^4)
    nlinarith [sq_nonneg (a^2-t^2)]
  calc
    _=(‖w‖^2)^2 := by ring
    _≤(L*∑ i,A i)^2 := pow_le_pow_left₀ (sq_nonneg _) hN 2
    _=L^2*(∑ i,A i)^2 := mul_pow _ _ _
    _≤L^2*(m*∑ i,(A i)^2) := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _≤L^2*(m*∑ i,2*E i) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>hE i)) (Nat.cast_nonneg _)) (sq_nonneg _)
    _=_ := by rw [←Finset.mul_sum]; dsimp [L,m,E,nativeBishopCRVectorFourthFactor]; ring

#print axioms native_bishop_CR_frozen_vector_norm_fourth_le_coordinates
end CannasHarness.Smooth.Ch11HoferNativeBubble
