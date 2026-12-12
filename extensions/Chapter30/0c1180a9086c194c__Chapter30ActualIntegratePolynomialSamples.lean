import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integrating actual fiberwise polynomials from finitely
many honest integrable clock samples. No measurability or
integrability of a separately chosen coefficient presentation
is postulated: the fixed inverse Vandermonde yields it. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Function Filter Matrix MeasureTheory Polynomial
open scoped BigOperators Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle

private theorem eval_eq_sum_fin_of_degree {n : ℕ} (p : ℝ[X])
    (hp : p.natDegree≤n) (t : ℝ) :
    p.eval t=∑ i : Fin (n+1), p.coeff i * t^(i:ℕ) := by
  have hh := Fin.sum_univ_eq_sum_range (n:=n+1) (fun i : ℕ => p.coeff i * t^i)
  exact (p.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp) t).trans hh.symm

/-- Integration preserves the degree bound. It is sufficient
to control the given family at n+1 distinct clock samples. -/
theorem actual_integral_polynomial_from_samples {D : Type*} [MeasurableSpace D] {n : ℕ}
    (μ : Measure D) (q : D→ℝ[X]) (hDegree : ∀ᵐ x ∂μ, (q x).natDegree≤n)
    (sample : Fin (n+1)→ℝ) (hSample : Injective sample)
    (hIntegrable : ∀ j, Integrable (fun x => (q x).eval (sample j)) μ) :
    ∃ P : ℝ[X], P.natDegree≤n ∧
      ∀ t : ℝ, Integrable (fun x => (q x).eval t) μ ∧
        (∫ x, (q x).eval t ∂μ)=P.eval t := by
  let A := Matrix.vandermonde sample
  have hInv : IsUnit A.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hSample)
  let p : D→Fin (n+1)→ℝ := fun x i => (q x).coeff i
  let v : D→Fin (n+1)→ℝ := fun x i => (q x).eval (sample i)
  have hCoeff : ∀ᵐ x ∂μ, p x=A⁻¹ *ᵥ v x := by
    filter_upwards [hDegree] with x hx
    have hAx : A *ᵥ p x=v x := by
      funext j
      rw [Matrix.mulVec, dotProduct]
      change (∑ i : Fin (n+1), (sample j)^(i:ℕ)*(q x).coeff i)=(q x).eval (sample j)
      simpa only [mul_comm] using (eval_eq_sum_fin_of_degree (q x) hx (sample j)).symm
    rw [←hAx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hInv, Matrix.one_mulVec]
  have hCi (i : Fin (n+1)) : Integrable (fun x => p x i) μ := by
    have h : Integrable (fun x => (A⁻¹ *ᵥ v x) i) μ :=
      integrable_finsetSum Finset.univ (fun j _ => (hIntegrable j).const_mul (A⁻¹ i j))
    exact h.congr (hCoeff.mono (fun x he => (congrFun he i).symm))
  let P : ℝ[X] := ∑ i : Fin (n+1), Polynomial.C (∫ x, p x i ∂μ)*X^(i:ℕ)
  have hP : P.natDegree≤n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
      (Nat.lt_succ_iff.mp i.isLt))
  refine ⟨P,hP,fun t => ?_⟩
  have hRep : (fun x => (q x).eval t)=ᵐ[μ] (fun x => ∑ i, p x i*t^(i:ℕ)) :=
    hDegree.mono fun x hx => eval_eq_sum_fin_of_degree (q x) hx t
  have hInt (i : Fin (n+1)) : Integrable (fun x => p x i*t^(i:ℕ)) μ := (hCi i).mul_const _
  refine ⟨(integrable_finsetSum Finset.univ (fun i _ => hInt i)).congr hRep.symm,?_⟩
  rw [integral_congr_ae hRep,integral_finsetSum Finset.univ (fun i _ => hInt i)]
  simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,integral_mul_const]

#print axioms actual_integral_polynomial_from_samples
end CannasHarness.Smooth.Ch30BookCircle
