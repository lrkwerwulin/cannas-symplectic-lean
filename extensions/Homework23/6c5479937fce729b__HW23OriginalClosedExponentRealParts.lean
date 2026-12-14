import CannasHarness.HW23ActualHaarCartanCoordinateD
import CannasHarness.HW23ActualCartanExponentComplexParts

/-! Consecutive real or imaginary coefficients of the original closed
Cartan tensor satisfy the actual ordinary d / contraction recurrence.
The checked generic exponent-projection formula is reused; no quotient
or supplied coefficient differential is involved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M

private theorem rightProjection_coeff_self (j : ℕ) (p : ℂ[X]) :
    (hw23RightPolynomialExponent j p).coeff j = p.coeff j := by
  change ((p.coeff j) • (X : ℂ[X])^j).coeff j = p.coeff j
  rw [Polynomial.smul_X_eq_monomial,Polynomial.coeff_monomial_same]

omit [FiniteDimensional ℝ E] in
private theorem realCoeff_originalProjection (j : ℕ) (r : ℂ →ₗ[ℝ] ℝ) (t : Cartan) :
    hw23ActualCoeffWith j r (hw23OriginalExponentProj j t) = hw23ActualCoeffWith j r t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a p =>
    simp only [hw23OriginalExponentProj, TensorProduct.map_tmul, LinearMap.id_apply,
      hw23ActualCoeffWith_tmul,rightProjection_coeff_self]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

omit [FiniteDimensional ℝ E] in
private theorem realCoeff_ordinaryProjection (j : ℕ) (r : ℂ →ₗ[ℝ] ℝ)
    (d : Forms →ₗ[ℝ] Forms) (t : Cartan) :
    hw23ActualCoeffWith j r (ordinaryTimesOne d (hw23OriginalExponentProj j t)) =
      d (hw23ActualCoeffWith j r t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a p =>
    simp only [hw23OriginalExponentProj, TensorProduct.map_tmul, LinearMap.id_apply,
      ordinaryTimesOne_tmul, hw23ActualCoeffWith_tmul,rightProjection_coeff_self,map_smul]
  | add a b ha hb => simp only [map_add,ha,hb]

omit [FiniteDimensional ℝ E] in
private theorem realCoeff_insertProjection_succ (j : ℕ) (r : ℂ →ₗ[ℝ] ℝ)
    (i : Forms →ₗ[ℝ] Forms) (t : Cartan) :
    hw23ActualCoeffWith (j+1) r (insertTimesX i (hw23OriginalExponentProj j t)) =
      i (hw23ActualCoeffWith j r t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a p =>
    simp only [hw23OriginalExponentProj, TensorProduct.map_tmul, LinearMap.id_apply,
      insertTimesX_tmul, hw23ActualCoeffWith_tmul,Polynomial.coeff_X_mul,
      rightProjection_coeff_self,map_smul]
  | add a b ha hb => simp only [map_add,ha,hb]


theorem hw23ActualClosedCartan_realCoeff_d_zero
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (r : ℂ →ₗ[ℝ] ℝ)
    (t : Cartan) (ht : actualCartanDifferential M h t = 0) :
    actualCartanOrdinary M h (hw23ActualCoeffWith 0 r t) = 0 := by
  have he := congrArg (fun q : Cartan => hw23ActualCoeffWith 0 r q)
    (hw23OriginalCartanD_exponent_zero h t)
  change hw23ActualCoeffWith 0 r (hw23OriginalExponentProj 0 (actualCartanDifferential M h t)) =
    hw23ActualCoeffWith 0 r (ordinaryTimesOne (actualCartanOrdinary M h) (hw23OriginalExponentProj 0 t)) at he
  rw [realCoeff_originalProjection,realCoeff_ordinaryProjection,ht,map_zero] at he
  exact he.symm

theorem hw23ActualClosedCartan_realCoeff_d_succ
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (r : ℂ →ₗ[ℝ] ℝ)
    (t : Cartan) (ht : actualCartanDifferential M h t = 0) (j : ℕ) :
    actualCartanOrdinary M h (hw23ActualCoeffWith (j+1) r t) =
      actualCartanContraction M h (hw23ActualCoeffWith j r t) := by
  have he := congrArg (fun q : Cartan => hw23ActualCoeffWith (j+1) r q)
    (hw23OriginalCartanD_exponent_succ h t j)
  change
    hw23ActualCoeffWith (j+1) r (hw23OriginalExponentProj (j+1) (actualCartanDifferential M h t)) =
      hw23ActualCoeffWith (j+1) r
        (ordinaryTimesOne (actualCartanOrdinary M h) (hw23OriginalExponentProj (j+1) t) -
          insertTimesX (actualCartanContraction M h) (hw23OriginalExponentProj j t)) at he
  rw [realCoeff_originalProjection,map_sub,realCoeff_ordinaryProjection,
    realCoeff_insertProjection_succ,ht,map_zero] at he
  exact sub_eq_zero.mp he.symm

#print axioms hw23ActualClosedCartan_realCoeff_d_zero
#print axioms hw23ActualClosedCartan_realCoeff_d_succ
end CannasHarness.HW23
