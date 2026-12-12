import CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualStockMonomialComposition
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner

/-- Literal product periodization is surjective including empty
index sets. This local input is only used for monomial composition. -/
private theorem stockPeriodization_lifts {K:Type} :
    Surjective (actualTorusPeriodization (I:=K)) := by
  intro z
  choose t ht using fun k:K↦Circle.exp_surjective (z k)
  refine ⟨fun k↦t k/(2*Real.pi),funext fun k↦?_⟩
  change Circle.exp (2*Real.pi*(t k/(2*Real.pi)))=z k
  rw [mul_div_cancel₀]
  · exact ht k
  · exact mul_ne_zero (by norm_num) Real.pi_ne_zero

private theorem integerTorusHom_lift_apply {U V:Type} [Fintype U] [Fintype V]
    (A:U→V→ℤ) (s:V→ℝ) :
    integerTorusHom A (actualTorusPeriodization s)=actualTorusPeriodization (actualRealPeriodMatrix A s) := by
  simpa only [one_smul] using actualIntegerTorusHom_periodLine A s 1

/-- The true stock monomials compose by multiplication of their
literal signed integer columns, with no injectivity/surjectivity or
choice of complex logarithm imposed on either monomial map. -/
theorem actualStockMonomial_comp_apply {N U V:Type} [Fintype N] [Fintype U] [Fintype V]
    (A:N→U→ℤ) (C:U→V→ℤ) (B:N→V→ℤ)
    (h:∀n:N,∀v:V,B n v=∑u:U,A n u*C u v) (z:V→Circle) :
    integerTorusHom A (integerTorusHom C z)=integerTorusHom B z := by
  obtain ⟨s,rfl⟩:=stockPeriodization_lifts z
  rw [integerTorusHom_lift_apply,integerTorusHom_lift_apply,integerTorusHom_lift_apply]
  congr 1
  funext n
  change (∑u:U,(A n u:ℝ)*∑v:V,(C u v:ℝ)*s v)=
    ∑v:V,(B n v:ℝ)*s v
  simp only [h,Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _↦Finset.sum_congr rfl (fun _ _↦?_))
  ring

/-- The literal identity integer matrix produces the unchanged
element of the original stock torus. -/
theorem actualStockMonomial_identity {K:Type} [Fintype K] [DecidableEq K] (z:K→Circle) :
    integerTorusHom (fun a b:K↦if a=b then (1:ℤ) else 0) z=z := by
  funext k
  change (∏j:K,z j^(if k=j then (1:ℤ) else 0))=z k
  rw [Finset.prod_eq_single k]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- Splitting the actual integer product on a sum index introduces
neither a square root nor a replacement torus. -/
theorem actualStockMonomial_sum_elim {N I J:Type} [Fintype N] [Fintype I] [Fintype J]
    (B:N→(I⊕J)→ℤ) (u:I→Circle) (v:J→Circle) :
    integerTorusHom B (Sum.elim u v)=
      integerTorusHom (fun n i↦B n (Sum.inl i)) u*
      integerTorusHom (fun n j↦B n (Sum.inr j)) v := by
  funext n
  change (∏k:I⊕J,(Sum.elim u v k) ^ B n k)=
    (∏i:I,u i ^ B n (Sum.inl i))*(∏j:J,v j^B n (Sum.inr j))
  rw [Fintype.prod_sum_type]
  rfl

#print axioms actualStockMonomial_comp_apply
#print axioms actualStockMonomial_identity
#print axioms actualStockMonomial_sum_elim
end CannasHarness.Chapter28ActualStockMonomialComposition
