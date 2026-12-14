import CannasHarness.HW23ExteriorDerivativeModelConstituent

/-! Prove the arbitrary-degree wedge derivation rule for actual real chart
differentiation, from the first-principles constituent and a double
expansion in genuine constant wedges. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def realizeAlternatingLinear (n : ℕ) :
    (E [⋀^Fin n]→L[ℝ] ℝ) →ₗ[ℝ] EA (Module.Dual ℝ E) where
  toFun := realizeAlternatingExterior n
  map_add' f g := by
    simp only [realizeAlternatingExterior,ContinuousAlternatingMap.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [realizeAlternatingExterior,ContinuousAlternatingMap.smul_apply,smul_smul,
      RingHom.id_apply,Finset.smul_sum,smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem chartActualExtDeriv_sum {J : Type*} (n : ℕ) (s : Finset J)
    (a : J → E → E [⋀^Fin n]→L[ℝ] ℝ) (q : E)
    (h : ∀ i ∈ s, DifferentiableAt ℝ (a i) q) :
    extDeriv (fun u => ∑ j ∈ s, a j u) q = ∑ j ∈ s, extDeriv (a j) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : ContinuousAlternatingMap.alternatizeUncurryFin (0 : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℝ) = 0 := by
      rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,map_zero]
    simpa [extDeriv] using hz
  | @insert a' s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [extDeriv_fun_add (h a' (Finset.mem_insert_self _ _))
      (DifferentiableAt.fun_sum (fun i hi => h i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

theorem chartExteriorD_weightedSum {J : Type*} [Fintype J] (n : ℕ)
    (f : J → E → ℝ) (a : J → EA (Module.Dual ℝ E)) (q : E)
    (hf : ∀ i, DifferentiableAt ℝ (f i) q)
    (ha : ∀ i, a i ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) :
    chartExteriorD n (fun u => ∑ i, f i u • a i) q =
      ∑ i, ι ℝ (fderiv ℝ (f i) q).toLinearMap * a i := by
  let A := fun (i : J) (u : E) => exteriorTupleContinuous n (f i u • a i)
  have hA (i : J) : DifferentiableAt ℝ (A i) q := by
    have he : A i = fun u => f i u • exteriorTupleContinuous n (a i) :=
      funext (fun u => (exteriorTupleContinuous n).map_smul (f i u) _)
    rw [he]
    exact (hf i).smul_const _
  have hSum : (fun u => exteriorTupleContinuous n (∑ i, f i u • a i)) =
      fun u => ∑ i, A i u := funext (fun u => map_sum (exteriorTupleContinuous (E := E) n) _ _)
  unfold chartExteriorD
  rw [hSum,chartActualExtDeriv_sum n Finset.univ A q (fun i _ => hA i)]
  change realizeAlternatingLinear (n+1) (∑ i, extDeriv (A i) q) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => chartExteriorD_const_smul n (f i) (hf i) (ha i))

omit [FiniteDimensional ℝ E] in
theorem chartExteriorD_monomialProduct (n : ℕ) (f g : E → ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    {a : EA (Module.Dual ℝ E)} (ha : a ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) (b : EA (Module.Dual ℝ E)) :
    ι ℝ (fderiv ℝ (fun q => f q * g q) x).toLinearMap * (a * b) =
      (ι ℝ (fderiv ℝ f x).toLinearMap * a) * (g x • b) +
        (-1:ℝ)^n • ((f x • a) * (ι ℝ (fderiv ℝ g x).toLinearMap * b)) := by
  let dF := ι ℝ (fderiv ℝ f x).toLinearMap
  let dG := ι ℝ (fderiv ℝ g x).toLinearMap
  have hOne : dG ∈ ⋀[ℝ]^1 (Module.Dual ℝ E) := by
    unfold exteriorPower
    rw [pow_one]
    exact ⟨(fderiv ℝ g x).toLinearMap,rfl⟩
  have hs : dG * a = (-1:ℝ)^n • (a * dG) := by
    simpa only [one_mul] using fibre_swap hOne ha
  have h := fderiv_fun_mul hf hg
  rw [h]
  simp only [ContinuousLinearMap.toLinearMap_add,ContinuousLinearMap.toLinearMap_smul,map_add,map_smul]
  change (f x • dG + g x • dF) * (a * b) =
     (dF * a) * (g x • b) + (-1:ℝ)^n • ((f x • a) * (dG * b))
  have eF : (dF * a) * (g x • b) = g x • (dF * (a*b)) := by
    rw [mul_smul_comm,mul_assoc]
  have eG : (-1:ℝ)^n • ((f x • a) * (dG*b)) = f x • (dG * (a*b)) := by
    rw [smul_mul_assoc,smul_comm ((-1:ℝ)^n),← mul_assoc a dG b,← smul_mul_assoc,← hs,mul_assoc]
  rw [eF,eG,add_mul,smul_mul_assoc,smul_mul_assoc,add_comm]

#print axioms chartActualExtDeriv_sum
#print axioms chartExteriorD_weightedSum
#print axioms chartExteriorD_monomialProduct

end CannasHarness.HW23
