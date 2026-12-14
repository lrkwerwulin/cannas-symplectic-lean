import CannasHarness.HW23ModelOneExtDeriv

/-! Separation in degree two of the actual exterior algebra, not
an assumption of a comparison with alternating forms. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type*} [Fintype J]

theorem coframe_reconstruct (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (h : ∀ v : E, ∑ i, ε i v • e i = v) (a : Module.Dual ℝ E) :
    ∑ i, a (e i) • (ε i).toLinearMap = a := by
  ext q
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,smul_eq_mul]
  conv_lhs =>
    enter [2,i]
    rw [mul_comm,← smul_eq_mul,← map_smul]
  rw [← map_sum,h]

def reconstructTwo (e : J → E) (ε : J → E →L[ℝ] ℝ) :
    EA (Module.Dual ℝ E) →ₗ[ℝ] EA (Module.Dual ℝ E) :=
  ∑ i, ∑ j, (evaluateTwo (e i) (e j)).smulRight
    (ι ℝ (ε i).toLinearMap * ι ℝ (ε j).toLinearMap)

theorem reconstructTwo_formula (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (a : EA (Module.Dual ℝ E)) :
    reconstructTwo e ε a = ∑ i, ∑ j, evaluateTwo (e i) (e j) a •
      (ι ℝ (ε i).toLinearMap * ι ℝ (ε j).toLinearMap) := by
  simp [reconstructTwo,LinearMap.sum_apply]

theorem summed_wedge (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (h : ∀ v : E, ∑ i, ε i v • e i = v) (a b : Module.Dual ℝ E) :
    ∑ i, ∑ j, (a (e i) * b (e j)) •
      (ι ℝ (ε i).toLinearMap * ι ℝ (ε j).toLinearMap) = ι ℝ a * ι ℝ b := by
  have ha : ∑ i, a (e i) • ι ℝ (ε i).toLinearMap = ι ℝ a := by
    simp_rw [← map_smul]; rw [← map_sum,coframe_reconstruct e ε h]
  have hb : ∑ j, b (e j) • ι ℝ (ε j).toLinearMap = ι ℝ b := by
    simp_rw [← map_smul]; rw [← map_sum,coframe_reconstruct e ε h]
  rw [← ha,← hb,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,mul_smul]

theorem reconstructTwo_wedge (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (h : ∀ v : E, ∑ i, ε i v • e i = v) (a b : Module.Dual ℝ E) :
    reconstructTwo e ε (ι ℝ a * ι ℝ b) = (2:ℝ) • (ι ℝ a * ι ℝ b) := by
  rw [reconstructTwo_formula]
  simp only [evaluateTwo_wedge,sub_smul,Finset.sum_sub_distrib]
  rw [summed_wedge e ε h a b]
  conv_lhs =>
    arg 2
    enter [2,i,2,j]
    rw [mul_comm]
  rw [summed_wedge e ε h b a]
  have hs : ι ℝ b * ι ℝ a = -(ι ℝ a * ι ℝ b) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap b a)
  rw [hs,sub_neg_eq_add,two_smul]

theorem reconstructTwo_homogeneous (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (h : ∀ v : E, ∑ i, ε i v • e i = v)
    {a : EA (Module.Dual ℝ E)} (ha : a ∈ ⋀[ℝ]^2 (Module.Dual ℝ E)) :
    reconstructTwo e ε a = (2:ℝ) • a := by
  unfold exteriorPower at ha
  rw [pow_two] at ha
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact reconstructTwo_wedge e ε h u v
  | add x _ y _ hx hy => rw [map_add,smul_add,hx,hy]

theorem evaluateTwo_separates (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (h : ∀ v : E, ∑ i, ε i v • e i = v)
    {a b : EA (Module.Dual ℝ E)} (ha : a ∈ ⋀[ℝ]^2 (Module.Dual ℝ E))
    (hb : b ∈ ⋀[ℝ]^2 (Module.Dual ℝ E))
    (he : ∀ u v : E, evaluateTwo u v a = evaluateTwo u v b) : a = b := by
  have hh : reconstructTwo e ε a = reconstructTwo e ε b := by
    rw [reconstructTwo_formula,reconstructTwo_formula]
    simp only [he]
  rw [reconstructTwo_homogeneous e ε h ha,reconstructTwo_homogeneous e ε h hb] at hh
  exact (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)) hh

theorem localOneD_frame_independent (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (h : ∀ v : E, ∑ i, ε i v • e i = v)
    {K : Type*} [Fintype K] (e' : K → E) (ε' : K → E →L[ℝ] ℝ)
    (h' : ∀ v : E, ∑ i, ε' i v • e' i = v)
    (w : E → E →L[ℝ] ℝ) (p : E) :
    localOneD e ε w p = localOneD e' ε' w p := by
  apply evaluateTwo_separates e ε h (localOneD_degree e ε w p) (localOneD_degree e' ε' w p)
  intro u v
  rw [localOneD_eval e ε h, localOneD_eval e' ε' h']

#print axioms coframe_reconstruct
#print axioms reconstructTwo_formula
#print axioms summed_wedge
#print axioms reconstructTwo_wedge
#print axioms reconstructTwo_homogeneous
#print axioms evaluateTwo_separates
#print axioms localOneD_frame_independent

end CannasHarness.HW23
