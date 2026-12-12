import CannasHarness.Receipt_7ff2f9ce43d21e26
import CannasHarness.Chapter13RawTwoFormPairing
import Mathlib.LinearAlgebra.Pi
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch08NativeLinearDarboux
open Ch13RawTwoFormPairing

/-- A real native alternating nondegenerate tensor admits an ACTUAL
continuous linear standardization, including dimension zero. No basis,
Lagrangian, compatible complex structure, or standardizer is supplied. -/
theorem actual_linear_darboux (n : ℕ) (A : TwoForm (DarbouxModel n))
    (hnd : ∀ u,(∀ v,A ![u,v]=0)→u=0) :
    ∃ L : DarbouxModel n ≃L[ℝ] DarbouxModel n,
      ∀ u v,A ![u,v]=standardFormValue (L u) (L v) := by
  classical
  let Ω:=asBilinear A
  have hΩ (u v : DarbouxModel n) : Ω u v=A ![u,v] := asBilinear_apply A u v
  have hsk (u v : DarbouxModel n) : Ω u v = -Ω v u := by
    rw [hΩ,hΩ];exact twoForm_swap A u v
  obtain ⟨k,m,b,hrad,hee,hff,hef⟩:=CannasHarness.standard_form Ω hsk
  have hk:k=0 := by
    by_contra hn
    let i : Fin k:=⟨0,Nat.pos_of_ne_zero hn⟩
    exact b.ne_zero _ (hnd _ (fun v=>(hΩ _ v).symm.trans (hrad i v)))
  subst k
  have hd : 2*n=2*m := by
    simpa [DarbouxModel,Fintype.card_sum,two_mul] using Module.finrank_eq_card_basis b
  have hm:m=n := by omega
  subst m
  let ei : (Fin 0 ⊕ (Fin n⊕Fin n))≃(Fin n⊕Fin n):=Equiv.emptySum _ _
  let b₀:=b.reindex ei
  have hb₀ (i : Fin n⊕Fin n) : b₀ i=b (.inr i):=by
    simp only [b₀,Module.Basis.reindex_apply];rfl
  have hEE (i j : Fin n): Ω (b₀ (.inl i)) (b₀ (.inl j))=0 := by
    rw [hb₀,hb₀];exact hee i j
  have hFF (i j : Fin n): Ω (b₀ (.inr i)) (b₀ (.inr j))=0 := by
    rw [hb₀,hb₀];exact hff i j
  have hEF (i j : Fin n): Ω (b₀ (.inl i)) (b₀ (.inr j))=(if i=j then 1 else 0) := by
    rw [hb₀,hb₀];exact hef i j
  have hFE (i j : Fin n): Ω (b₀ (.inr i)) (b₀ (.inl j))= -(if j=i then 1 else 0) := by
    rw [hsk,hEF]
  let le : DarbouxModel n ≃ₗ[ℝ] DarbouxModel n :=
    (b₀.equivFun.trans (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ)).trans
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv.prodCongr
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv)
  let L : DarbouxModel n ≃L[ℝ] DarbouxModel n:=le.toContinuousLinearEquiv
  have hL₁ (u : DarbouxModel n) (i : Fin n) : (L u).1 i=b₀.repr u (.inl i):=rfl
  have hL₂ (u : DarbouxModel n) (i : Fin n) : (L u).2 i=b₀.repr u (.inr i):=rfl
  refine ⟨L,?_⟩
  intro u v
  rw [←hΩ]
  change Ω u v=∑ i : Fin n, ((L u).1 i*(L v).2 i-(L v).1 i*(L u).2 i)
  simp_rw [hL₁,hL₂]
  conv_lhs=>rw [←b₀.sum_repr u,←b₀.sum_repr v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp only [Fintype.sum_sum_type,hEE,hFF,hEF,hFE,mul_zero,Finset.sum_const_zero,
    zero_add,add_zero,mul_ite,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    mul_neg,Finset.sum_neg_distrib]
  simp only [mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_sub_distrib]
  simp only [mul_comm,sub_eq_add_neg]
  ring


#print axioms actual_linear_darboux
end CannasHarness.Smooth.Ch08NativeLinearDarboux
