import CannasHarness.HW23ExteriorContraction
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Tag a genuine exterior generator by the degree-one monomial in a
polynomial over that same (possibly noncommutative) exterior algebra.
Its linear coefficient maps are the actual exterior degree components. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open ExteriorAlgebra Polynomial
namespace CannasHarness.HW23
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def hw23FibreDegreeSeries (V : Type) [AddCommGroup V] [Module ℝ V] :
    EA V →ₐ[ℝ] (EA V)[X] :=
  ExteriorAlgebra.lift ℝ ⟨((monomial 1).restrictScalars ℝ).comp (ι ℝ), fun v => by
    change monomial 1 (ι ℝ v) * monomial 1 (ι ℝ v) = 0
    rw [monomial_mul_monomial,ExteriorAlgebra.ι_sq_zero,monomial_zero_right]⟩

theorem hw23FibreDegreeSeries_gen (v : V) :
    hw23FibreDegreeSeries V (ι ℝ v) = monomial 1 (ι ℝ v) := by
  simp only [hw23FibreDegreeSeries,lift_ι_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply]

theorem hw23FibreDegreeSeries_pure {i : ℕ} {a : EA V} (ha : a ∈ ⋀[ℝ]^i V) :
    hw23FibreDegreeSeries V a = monomial i a := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes,Polynomial.algebraMap_apply,monomial_zero_left]
  | add x y i _ _ hx hy => rw [map_add,hx,hy,map_add]
  | mem_mul w hw i a ha ih =>
    obtain ⟨v,rfl⟩ := hw
    rw [map_mul,hw23FibreDegreeSeries_gen,ih,monomial_mul_monomial,Nat.add_comm]

def hw23FibreGradePart (V : Type) [AddCommGroup V] [Module ℝ V] (n : ℕ) : EA V →ₗ[ℝ] EA V :=
  ((lcoeff (EA V) n).restrictScalars ℝ).comp (hw23FibreDegreeSeries V).toLinearMap

theorem hw23FibreGradePart_of_same {i : ℕ} {a : EA V} (ha : a ∈ ⋀[ℝ]^i V) :
    hw23FibreGradePart V i a = a := by
  change (hw23FibreDegreeSeries V a).coeff i = a
  rw [hw23FibreDegreeSeries_pure ha,coeff_monomial_same]

theorem hw23FibreGradePart_of_other {i j : ℕ} {a : EA V}
    (ha : a ∈ ⋀[ℝ]^i V) (h : i ≠ j) : hw23FibreGradePart V j a = 0 := by
  change (hw23FibreDegreeSeries V a).coeff j = 0
  rw [hw23FibreDegreeSeries_pure ha,coeff_monomial,if_neg h]

theorem hw23FibreGradePart_mul (n : ℕ) (a b : EA V) :
    hw23FibreGradePart V n (a*b) =
      ∑ ij ∈ Finset.antidiagonal n, hw23FibreGradePart V ij.1 a * hw23FibreGradePart V ij.2 b := by
  change (hw23FibreDegreeSeries V (a*b)).coeff n = _
  rw [map_mul,coeff_mul]
  rfl

theorem hw23FibreGradePart_mem (n : ℕ) (a : EA V) :
    hw23FibreGradePart V n a ∈ ⋀[ℝ]^n V := by
  induction a using ExteriorAlgebra.induction generalizing n with
  | algebraMap r =>
    have ha : algebraMap ℝ (EA V) r ∈ ⋀[ℝ]^0 V := by
      unfold exteriorPower
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨r,rfl⟩
    cases n with
    | zero => rw [hw23FibreGradePart_of_same ha]; exact ha
    | succ n => rw [hw23FibreGradePart_of_other ha (by omega)]; exact Submodule.zero_mem _
  | ι v =>
    have ha : ι ℝ v ∈ ⋀[ℝ]^1 V := by
      unfold exteriorPower
      rw [pow_one]
      exact LinearMap.mem_range_self _ v
    by_cases hh : 1=n
    · subst n; rw [hw23FibreGradePart_of_same ha]; exact ha
    · rw [hw23FibreGradePart_of_other ha hh]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ (ha n) (hb n)
  | mul a b ha hb =>
    rw [hw23FibreGradePart_mul]
    apply Submodule.sum_mem
    intro i hi
    have he := fibre_wedge (ha i.1) (hb i.2)
    rwa [Finset.mem_antidiagonal.mp hi] at he

#print axioms hw23FibreDegreeSeries_gen
#print axioms hw23FibreDegreeSeries_pure
#print axioms hw23FibreGradePart_of_same
#print axioms hw23FibreGradePart_of_other
#print axioms hw23FibreGradePart_mul
#print axioms hw23FibreGradePart_mem
end CannasHarness.HW23
