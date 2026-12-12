import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-! Actual strict positivity of the determinant used in the original
Liouville chart coefficient. Deform an invertible skew matrix from the
identity along a path that never loses its trivial kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Matrix Module
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30LiteralLiouville

variable {ι : Type*} [Fintype ι]

/-- Skewness kills the actual real quadratic form, with the
literal transpose sign, not an orientation choice. -/
theorem actual_real_skew_dot_mulVec_self_zero
    (A : Matrix ι ι ℝ) (hA : A.transpose=-A) (v : ι→ℝ) :
    dotProduct v (A.mulVec v)=0 := by
  have h : dotProduct v (A.mulVec v) = -dotProduct v (A.mulVec v) := by
    calc
      _ = dotProduct (Matrix.vecMul v A) v := Matrix.dotProduct_mulVec v A v
      _ = dotProduct (A.transpose.mulVec v) v := by rw [Matrix.mulVec_transpose]
      _ = _ := by rw [hA,Matrix.neg_mulVec,neg_dotProduct,dotProduct_comm (A.mulVec v) v]
  linarith

private theorem actual_real_self_dot_zero {v : ι→ℝ} :
    dotProduct v v=0 ↔ v=0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).trans
    (by simp [funext_iff])

variable [DecidableEq ι]

theorem actual_real_nondegenerate_skew_matrix_det_pos
    (A : Matrix ι ι ℝ) (hA : A.transpose=-A)
    (hK : ∀ v : ι→ℝ, A.mulVec v=0→v=0) :
    0<A.det := by
  let B : ℝ→Matrix ι ι ℝ := fun t => (1-t) • (1 : Matrix ι ι ℝ)+t•A
  have htK (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (v : ι→ℝ) (hv : (B t).mulVec v=0) : v=0 := by
    by_cases h : t=1
    · apply hK v
      simpa only [B,h,sub_self,zero_smul,one_smul,zero_add] using hv
    · have hne : 1-t≠0 := (sub_pos.mpr (lt_of_le_of_ne ht.2 h)).ne'
      have he := congrArg (fun z : ι→ℝ => dotProduct v z) hv
      change dotProduct v ((B t).mulVec v)=dotProduct v 0 at he
      simp only [B,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,
        dotProduct_smul,smul_eq_mul,actual_real_skew_dot_mulVec_self_zero A hA,
        mul_zero,add_zero,dotProduct_zero] at he
      exact actual_real_self_dot_zero.mp ((mul_eq_zero.mp he).resolve_left hne)
  let f : ℝ→ℝ := fun t => (B t).det
  have hN (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : f t≠0 := by
    have hIn : Injective (B t).mulVec := by
      intro u v huv
      apply sub_eq_zero.mp
      apply htK t ht (u-v)
      rw [Matrix.mulVec_sub,huv,sub_self]
    exact ((Matrix.isUnit_iff_isUnit_det (B t)).mp (Matrix.mulVec_injective_iff_isUnit.mp hIn)).ne_zero
  have hC : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)).matrix_det
  have h0 : f 0=1 := by simp [f,B]
  have h1 : f 1=A.det := by simp [f,B]
  by_contra h
  have hs : (0:ℝ)∈Icc (f 1) (f 0) := by rw [h0,h1]; exact ⟨le_of_not_gt h,zero_le_one⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hC.continuousOn hs
  exact hN t ht he

section Native
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def rightSlot (a : E [⋀^Fin 2]→L[ℝ]ℝ) (u : E) : E→ₗ[ℝ]ℝ :=
  a.toAlternatingMap.toMultilinearMap.toLinearMap ![u,0] (1:Fin 2)

private theorem rightSlot_apply (a : E [⋀^Fin 2]→L[ℝ]ℝ) (u v : E) :
    rightSlot a u v=a ![u,v] := by
  change a (Function.update ![u,0] (1:Fin 2) v)=a ![u,v]
  congr 1
  funext j
  fin_cases j <;> simp

theorem actual_alternating_two_slots_swap (a : E [⋀^Fin 2]→L[ℝ]ℝ) (u v : E) :
    a ![v,u] = -a ![u,v] := by
  have h : (![u,v] : Fin 2→E) ∘ Equiv.swap 0 1 = ![v,u] := by
    funext i
    fin_cases i <;> simp [Function.comp_apply]
  have he := a.toAlternatingMap.map_swap ![u,v] (by decide : (0:Fin 2)≠1)
  rw [h] at he
  exact he

/-- Works in the actual supplied ordered coordinate basis, including
the dimension-zero convention det(empty)=1. -/
theorem actual_nondegenerate_alternating_two_form_coordinate_det_pos
    (b : Basis ι ℝ E) (a : E [⋀^Fin 2]→L[ℝ]ℝ)
    (hND : ∀ u : E, (∀ v : E, a ![u,v]=0) → u=0) :
    0<Matrix.det (show Matrix ι ι ℝ from fun i j => a ![b i,b j]) := by
  let A : Matrix ι ι ℝ := fun i j => a ![b i,b j]
  have hs : A.transpose=-A := by
    ext i j
    exact actual_alternating_two_slots_swap a (b i) (b j)
  apply actual_real_nondegenerate_skew_matrix_det_pos A hs
  intro x hx
  let z := b.equivFun.symm x
  have he (i : ι) : a ![b i,z]=0 := by
    have h := congrFun hx i
    change (∑ j,a ![b i,b j]*x j)=0 at h
    rw [←rightSlot_apply a (b i) z,show z=∑ j,x j • b j from b.equivFun_symm_apply x,map_sum]
    simpa only [map_smul,smul_eq_mul,rightSlot_apply,mul_comm] using h
  have hU (i : ι) : rightSlot a z (b i)=0 := by
    rw [rightSlot_apply,actual_alternating_two_slots_swap,he,neg_zero]
  have hZ : z=0 := by
    apply hND z
    intro u
    rw [←rightSlot_apply a z u,←b.sum_equivFun u,map_sum]
    simp only [map_smul,hU,smul_zero,Finset.sum_const_zero]
  apply b.equivFun.symm.injective
  exact hZ.trans (map_zero b.equivFun.symm).symm
end Native

#print axioms actual_real_skew_dot_mulVec_self_zero
#print axioms actual_real_nondegenerate_skew_matrix_det_pos
#print axioms actual_alternating_two_slots_swap
#print axioms actual_nondegenerate_alternating_two_form_coordinate_det_pos
end CannasHarness.Smooth.Ch30LiteralLiouville
