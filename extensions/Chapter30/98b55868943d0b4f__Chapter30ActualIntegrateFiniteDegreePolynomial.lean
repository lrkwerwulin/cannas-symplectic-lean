import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite coefficient extraction is sampled at m+1 genuine clocks.
No topology on the polynomial coefficient maps is needed or assumed:
their measurability and integrability follow from native small-clock
values and exact interpolation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
noncomputable section
open Set Function MeasureTheory Polynomial
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30NativeVolume

variable {m : ℕ}
local notation "Nodes" => Fin (m+1)
local notation "rest(" i ")" => (Finset.univ.erase i)

def actualNativePolynomialSampleBasis (τ : Nodes→ℝ) (i : Nodes) : Polynomial ℝ :=
  C ((∏ j ∈ rest(i), (τ i-τ j))⁻¹) * ∏ j ∈ rest(i), (X-C (τ j))

local notation "L" => actualNativePolynomialSampleBasis

theorem actual_native_sample_basis_degree (τ : Nodes→ℝ) (i : Nodes) :
    (L τ i).natDegree≤m := by
  unfold actualNativePolynomialSampleBasis
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ rest(i),(1:ℕ) := Finset.sum_le_sum fun j _=>natDegree_X_sub_C_le (τ j)
    _ = m := by simp

theorem actual_native_sample_basis_eval (τ : Nodes→ℝ) (hτ : Injective τ) (i j : Nodes) :
    (L τ i).eval (τ j)=if i=j then 1 else 0 := by
  unfold actualNativePolynomialSampleBasis
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl,inv_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.mpr (fun a ha=>
      sub_ne_zero.mpr (hτ.ne (Finset.mem_erase.mp ha).1.symm))
  · have hzero : (∏ a ∈ rest(i),(τ j-τ a))=0 :=
      Finset.prod_eq_zero (f:=fun a=>τ j-τ a)
        (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩) (sub_self _)
    rw [if_neg hij,hzero,mul_zero]

theorem actual_native_degree_limited_sample_expansion
    (τ : Nodes→ℝ) (hτ : Injective τ) (P : Polynomial ℝ) (hP : P.natDegree≤m) :
    P=∑ i : Nodes,C (P.eval (τ i)) * L τ i := by
  let P' : Polynomial ℝ := ∑ i : Nodes,C (P.eval (τ i)) * L τ i
  have hP' : P'.natDegree≤m := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _=> ?_
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact actual_native_sample_basis_degree τ i
  apply eq_of_natDegree_lt_card_of_eval_eq P P' hτ
  · intro j
    simp only [P',eval_finsetSum,eval_mul,eval_C,actual_native_sample_basis_eval τ hτ]
    simp [mul_ite]
  · exact (max_le hP hP').trans_lt (by simp)

/-- Explicit interior clocks, usable also at degree zero. -/
theorem exists_actual_native_distinct_samples_in_small_clock (r : ℝ) (hr : 0<r) :
    ∃ τ : Nodes→ℝ,Injective τ ∧ ∀ i,|τ i|<r := by
  let d : ℝ := ((m+1:ℕ):ℝ)
  have hd : 0<d := by dsimp [d]; positivity
  let τ (i : Fin (m+1)) : ℝ := r/d*(i.val:ℝ)
  have hStep : 0<r/d := div_pos hr hd
  have hi : Injective τ := by
    intro i j h
    have hh : (i.val:ℝ)=(j.val:ℝ) := mul_left_cancel₀ (ne_of_gt hStep) h
    exact Fin.ext (by exact_mod_cast hh)
  have ht (i : Fin (m+1)) : |τ i|<r := by
    change |r/d*(i.val:ℝ)|<r
    rw [abs_of_nonneg (mul_nonneg hStep.le (Nat.cast_nonneg _))]
    calc
      _ < r/d*d := mul_lt_mul_of_pos_left (by
        dsimp only [d]
        exact_mod_cast i.isLt) hStep
      _ = r := div_mul_cancel₀ r (ne_of_gt hd)
  exact ⟨τ,hi,ht⟩

/-- Any polynomial agreeing with a flat volume on the genuine open
small clock must be constant. This is stronger than exhibiting one
constant interpolant. -/
theorem actual_degree_limited_polynomial_eq_const_of_small_clock
    (p : Polynomial ℝ) (hP : p.natDegree≤m) {r : ℝ} (hr : 0<r)
    (a : ℝ) (h : ∀ t : ℝ,|t|<r → p.eval t=a) :
    p=C a := by
  obtain ⟨τ,hτ,ht⟩ := exists_actual_native_distinct_samples_in_small_clock (m:=m) r hr
  apply eq_of_natDegree_lt_card_of_eval_eq p (C a) hτ
  · intro i
    rw [h _ (ht i),eval_C]
  · exact (max_le hP (by simp)).trans_lt (by simp)

variable {Q : Type*} [MeasurableSpace Q]

def actualNativeIntegratedClockPolynomial (μ : Measure Q) (τ : Nodes→ℝ)
    (P : Q→Polynomial ℝ) : Polynomial ℝ :=
  ∑ i : Nodes,C (∫ q,(P q).eval (τ i) ∂μ) * L τ i

/-- Integration is a genuine coefficient extraction, not an arbitrary
interpolant matching a few clock points. All evaluation functions,
as well as every literal coefficient, are integrable. -/
theorem actual_native_integrate_degree_limited_sampled
    (μ : Measure Q) (τ : Nodes→ℝ) (hτ : Injective τ) (P : Q→Polynomial ℝ)
    (hP : ∀ q,(P q).natDegree≤m) (hInt : ∀ i,Integrable (fun q=>(P q).eval (τ i)) μ) :
    let R := actualNativeIntegratedClockPolynomial μ τ P
    R.natDegree≤m ∧
      (∀ t : ℝ,Integrable (fun q=>(P q).eval t) μ ∧
        R.eval t=∫ q,(P q).eval t ∂μ) ∧
      ∀ k : ℕ,Integrable (fun q=>(P q).coeff k) μ ∧
        R.coeff k=∫ q,(P q).coeff k ∂μ := by
  let R := actualNativeIntegratedClockPolynomial μ τ P
  have hR : R.natDegree≤m := by
    unfold R actualNativeIntegratedClockPolynomial
    refine natDegree_sum_le_of_forall_le _ _ fun i _=>?_
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact actual_native_sample_basis_degree τ i
  have hEval (q : Q) (t : ℝ) :
      (P q).eval t=∑ i : Nodes,(P q).eval (τ i) * (L τ i).eval t := by
    have h := congrArg (Polynomial.eval t) (actual_native_degree_limited_sample_expansion τ hτ (P q) (hP q))
    simpa only [eval_finsetSum,eval_mul,eval_C] using h
  have hCoeff (q : Q) (k : ℕ) :
      (P q).coeff k=∑ i : Nodes,(P q).eval (τ i) * (L τ i).coeff k := by
    have h := congrArg (fun p : Polynomial ℝ=>p.coeff k)
      (actual_native_degree_limited_sample_expansion τ hτ (P q) (hP q))
    simpa only [finsetSum_coeff,coeff_C_mul] using h
  refine ⟨hR,?_,?_⟩
  · intro t
    have hI (i : Nodes) : Integrable (fun q=>(P q).eval (τ i) * (L τ i).eval t) μ :=
      (hInt i).mul_const _
    rw [funext (fun q=>hEval q t)]
    refine ⟨integrable_finsetSum _ (fun i _=>hI i),?_⟩
    unfold actualNativeIntegratedClockPolynomial
    simp only [eval_finsetSum,eval_mul,eval_C,integral_finsetSum _ (fun i _=>hI i),integral_mul_const]
  · intro k
    have hI (i : Nodes) : Integrable (fun q=>(P q).eval (τ i) * (L τ i).coeff k) μ :=
      (hInt i).mul_const _
    rw [funext (fun q=>hCoeff q k)]
    refine ⟨integrable_finsetSum _ (fun i _=>hI i),?_⟩
    unfold actualNativeIntegratedClockPolynomial
    simp only [finsetSum_coeff,coeff_C_mul,integral_finsetSum _ (fun i _=>hI i),integral_mul_const]

#print axioms actual_native_sample_basis_degree
#print axioms actual_native_sample_basis_eval
#print axioms actual_native_degree_limited_sample_expansion
#print axioms exists_actual_native_distinct_samples_in_small_clock
#print axioms actual_degree_limited_polynomial_eq_const_of_small_clock
#print axioms actual_native_integrate_degree_limited_sampled
end CannasHarness.Smooth.Ch30NativeVolume
