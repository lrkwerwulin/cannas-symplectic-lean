import CannasHarness.HW23NativeHigherExteriorInvariant

/-! Genuine insertion gives the alternating formula for wedging a single
covector. Then actual Mathlib extDeriv on a scalar multiple of a constant
pure exterior vector is wedge multiplication by its actual differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem evaluateExteriorTuple_prepend (n : ℕ) (v : Fin (n+1) → E)
    (w : Module.Dual ℝ E) {a : EA (Module.Dual ℝ E)}
    (ha : a ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) :
    evaluateExteriorTuple (n+1) v (ι ℝ w * a) =
      ∑ i : Fin (n+1), (-1:ℝ)^i.val * (w (v i) * evaluateExteriorTuple n (v ∘ i.succAbove) a) := by
  induction n generalizing a with
  | zero =>
    simp only [evaluateExteriorTuple, fibreInsert_mul, fibreInsert_gen,
      fibreInsert_zero_degree (evalVector (v 0)) ha,mul_zero,add_zero,map_mul]
    simp [evalVector]
  | succ n ih =>
    change evaluateExteriorTuple (n+1) (Fin.tail v) (fibreInsert (evalVector (v 0)) (ι ℝ w * a)) = _
    rw [fibreInsert_mul,fibreInsert_gen,parity_ι,neg_mul,← Algebra.smul_def,
      ← evaluateExteriorTupleLinear_apply,map_add,map_smul,map_neg]
    simp only [evaluateExteriorTupleLinear_apply,smul_eq_mul]
    have hc : fibreInsert (evalVector (v 0)) a ∈ ⋀[ℝ]^n (Module.Dual ℝ E) :=
      fibreInsert_degree _ ha
    have hSum := Fin.sum_univ_succ (fun i : Fin (n+2) =>
      (-1:ℝ)^i.val * (w (v i) * evaluateExteriorTuple (n+1) (v ∘ i.succAbove) a))
    rw [ih (Fin.tail v) hc,hSum]
    have eq (i : Fin (n+1)) :
        evaluateExteriorTuple (n+1) (v ∘ i.succ.succAbove) a =
          evaluateExteriorTuple n (Fin.tail v ∘ i.succAbove) (fibreInsert (evalVector (v 0)) a) := by
      have h0 : (v ∘ i.succ.succAbove) 0 = v 0 := by
        rw [Function.comp_apply,Fin.succ_succAbove_zero]
      have hTail : Fin.tail (v ∘ i.succ.succAbove) = Fin.tail v ∘ i.succAbove := by
        funext j
        change v (i.succ.succAbove j.succ) = v ((i.succAbove j).succ)
        rw [Fin.succ_succAbove_succ]
      change evaluateExteriorTuple n (Fin.tail (v ∘ i.succ.succAbove))
        (fibreInsert (evalVector ((v ∘ i.succ.succAbove) 0)) a) = _
      rw [h0,hTail]
    have hzero : v ∘ (0 : Fin (n+2)).succAbove = Fin.tail v := rfl
    rw [hzero,Fin.val_zero,pow_zero,one_mul]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [eq i,Fin.val_succ,pow_succ,mul_neg_one,neg_mul,Fin.tail]

variable [FiniteDimensional ℝ E]

def chartExteriorD (n : ℕ) (A : E → EA (Module.Dual ℝ E)) (q : E) : EA (Module.Dual ℝ E) :=
  realizeAlternatingExterior (n+1) (extDeriv (fun u => exteriorTupleContinuous n (A u)) q)

theorem chartExteriorD_degree (n : ℕ) (A : E → EA (Module.Dual ℝ E)) (q : E) :
    chartExteriorD n A q ∈ ⋀[ℝ]^(n+1) (Module.Dual ℝ E) :=
  realizeAlternatingExterior_degree (n+1) _

theorem chartExteriorD_const_smul (n : ℕ) (f : E → ℝ) {q : E} (hf : DifferentiableAt ℝ f q)
    {a : EA (Module.Dual ℝ E)} (ha : a ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) :
    chartExteriorD n (fun u => f u • a) q = ι ℝ (fderiv ℝ f q).toLinearMap * a := by
  have hOne : ι ℝ (fderiv ℝ f q).toLinearMap ∈ ⋀[ℝ]^1 (Module.Dual ℝ E) := by
    unfold exteriorPower
    rw [pow_one]
    exact ⟨(fderiv ℝ f q).toLinearMap,rfl⟩
  apply evaluateExteriorTuple_separates modelFrame modelCoframe modelCoframe_resolution
    (chartExteriorD_degree n _ q) (by simpa only [Nat.add_comm] using fibre_wedge hOne ha)
  intro v
  rw [evaluateExteriorTuple_prepend n v _ ha]
  change exteriorTupleContinuous (n+1) (chartExteriorD n (fun u => f u • a) q) v = _
  rw [chartExteriorD,exteriorTupleContinuous_realize]
  have hp : (fun u => exteriorTupleContinuous n (f u • a)) = fun u =>
      f u • exteriorTupleContinuous n a := funext (fun u => (exteriorTupleContinuous n).map_smul (f u) a)
  rw [hp,extDeriv_apply (hf.smul_const _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have he : (fun x => (f x • exteriorTupleContinuous n a) (i.removeNth v)) =
      fun x => f x • exteriorTupleContinuous n a (i.removeNth v) := rfl
  rw [he,fderiv_smul_const hf]
  simp only [ContinuousLinearMap.smulRight_apply,smul_eq_mul,exteriorTupleContinuous_apply,
    ContinuousLinearMap.coe_coe]
  change ((-1 : ℤ)^i.val) • (fderiv ℝ f q (v i) * evaluateExteriorTuple n (v ∘ i.succAbove) a) = _
  norm_num [zsmul_eq_mul]

#print axioms evaluateExteriorTuple_prepend
#print axioms chartExteriorD_degree
#print axioms chartExteriorD_const_smul

end CannasHarness.HW23
