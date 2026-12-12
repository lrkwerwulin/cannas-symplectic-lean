import CannasHarness.Chapter28MinimalHalfspaceSelection
import CannasHarness.Chapter28FiniteHalfspacesVertices
import Mathlib.LinearAlgebra.Pi

/-! From an actual orthant germ and an actual selected H-presentation,
every coordinate facet is detected by one of the selected ORIGINAL
normals. No active-list/basis-membership assumption is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set
namespace CannasHarness.Chapter28OrthantSelectedSupports
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28FiniteHalfspacesVertices
variable {V I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype J] [DecidableEq J]
  (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
  (S : ActualIrredundantHalfspaceSelection L c P)
  (C : V≃L[ℝ](J→ℝ)) (p : V) (U : Set V) (hU : IsOpen U) (hpU : p∈U)
  (hGerm : ∀x∈U,x∈P ↔ ∀j,C (x-p) j≤0)

omit [Fintype J] [DecidableEq J] in
include hGerm hpU in
theorem orthant_vertex_feasible : p∈P :=
  (hGerm p hpU).mpr (by intro j;simp)

omit [Fintype J] in
include hU hpU hGerm in
/-- An original active support has nonnegative coordinate coefficients,
derived by actual small inward rays in the unchanged carrier. -/
theorem actual_active_support_coeff_nonnegative (i : I) (hi : i∈S.indices)
    (ha : L i p=c i) (j : J) : 0≤L i (C.symm (Pi.single j 1)) := by
  obtain ⟨t,ht,hzU⟩ := actual_positive_ray_in_open U hU p hpU
    (-C.symm (Pi.single j 1))
  have hzP : p+t•(-C.symm (Pi.single j 1))∈P := by
    apply (hGerm _ hzU).mpr
    intro k
    simp only [add_sub_cancel_left,map_smul,map_neg,C.apply_symm_apply,Pi.smul_apply,
      Pi.neg_apply,smul_eq_mul]
    by_cases hkj : k=j
    · subst k
      simp [ht.le]
    · simp [Pi.single_eq_of_ne hkj]
  have hz := (show ∀a∈S.indices,L a (p+t•(-C.symm (Pi.single j 1)))≤c a by
    simpa only [S.carrier,selectedHalfspaceCarrier,mem_setOf_eq] using hzP) i hi
  simp only [map_add,map_smul,map_neg,smul_eq_mul,ha] at hz
  nlinarith

include hU hpU hGerm in
/-- Constructed detection of every true coordinate facet by an actual
selected original support, with its positive scalar fixed in sign. -/
theorem actual_coordinate_facet_has_selected_support (j : J) :
    ∃i∈S.indices,L i p=c i ∧ ∃a : ℝ,0<a ∧
      ∀x : V,L i x=a*C x j := by
  classical
  let v : V := C.symm (fun k : J ↦ if k=j then 0 else -1)
  let W : Set V := U∩(fun x : V ↦ p+2•(x-p)) ⁻¹' U
  have hW : IsOpen W := hU.inter (hU.preimage (by fun_prop))
  have hpW : p∈W := ⟨hpU,by simpa using hpU⟩
  obtain ⟨t,ht,hyW⟩ := actual_positive_ray_in_open W hW p hpW v
  let y := p+t•v
  let z := p+(2*t)•v
  have hyU : y∈U := hyW.1
  have hzU : z∈U := by
    have he : p+2•(p+t•v-p)=z := by dsimp [z];module
    exact he ▸ hyW.2
  have hv (k : J) : C v k=if k=j then 0 else -1 := by simp [v]
  have hyP : y∈P := by
    apply (hGerm y hyU).mpr
    intro k
    simp only [y,add_sub_cancel_left,map_smul,Pi.smul_apply,smul_eq_mul,hv]
    split_ifs <;> nlinarith
  have hzP : z∈P := by
    apply (hGerm z hzU).mpr
    intro k
    simp only [z,add_sub_cancel_left,map_smul,Pi.smul_apply,smul_eq_mul,hv]
    split_ifs <;> nlinarith
  have hFeas (x : V) (hx : x∈P) : ∀i∈S.indices,L i x≤c i := by
    simpa only [S.carrier,selectedHalfspaceCarrier,mem_setOf_eq] using hx
  have hAct : ∃i∈S.indices,L i y=c i := by
    by_contra hn
    have hStrict : ∀i∈S.indices,L i y<c i := by
      intro i hi
      exact lt_of_le_of_ne (hFeas y hyP i hi) (fun he ↦ hn ⟨i,hi,he⟩)
    let A : Set V := {x | ∀i∈S.indices,L i x<c i}
    have hA : IsOpen A := by
      have he : A=⋂i∈S.indices,{x | L i x<c i} := by ext x;simp [A]
      rw [he]
      exact isOpen_biInter_finset (fun i _ ↦ isOpen_lt (L i).continuous continuous_const)
    obtain ⟨s,hs,hw⟩ := actual_positive_ray_in_open (A∩U) (hA.inter hU)
      y ⟨hStrict,hyU⟩ (C.symm (Pi.single j 1))
    have hwP : y+s•C.symm (Pi.single j 1)∈P := by
      rw [S.carrier]
      exact fun i hi ↦ (hw.1 i hi).le
    have hj := (hGerm _ hw.2).mp hwP j
    have hYj : C (y-p) j=0 := by simp [y,hv]
    have he : y+s•C.symm (Pi.single j 1)-p=(y-p)+s•C.symm (Pi.single j 1) := by module
    rw [he,map_add,map_smul] at hj
    simp only [Pi.add_apply,Pi.smul_apply,C.apply_symm_apply,Pi.single_eq_same,
      smul_eq_mul,mul_one,hYj,zero_add] at hj
    exact (not_le_of_gt hs) hj
  obtain ⟨i,hi,hyEq⟩ := hAct
  have hpP := orthant_vertex_feasible P C p U hpU hGerm
  have hpi : L i p=c i := by
    have h0 := hFeas p hpP i hi
    have h2 := hFeas z hzP i hi
    have he : 2*L i y=L i p+L i z := by
      simp only [y,z,map_add,map_smul,smul_eq_mul]
      ring
    nlinarith
  have hCoeff (k : J) : 0≤L i (C.symm (Pi.single k 1)) :=
    actual_active_support_coeff_nonnegative L c P S C p U hU hpU hGerm i hi hpi k
  have hvZero : L i v=0 := by
    have he : L i y=L i p+t*L i v := by simp [y]
    nlinarith
  have hvSum : L i v=∑k : J,(if k=j then (0 : ℝ) else -1)*
      L i (C.symm (Pi.single k 1)) := by
    have h : (fun k : J ↦ if k=j then (0 : ℝ) else -1)=
        ∑k : J,(if k=j then (0 : ℝ) else -1)•Pi.single k 1 := by
      funext k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      simp
    change L i (C.symm (fun k : J ↦ if k=j then (0 : ℝ) else -1))=_
    rw [h,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul]
  have hSumZero : (∑k : J,if k=j then (0 : ℝ) else
      L i (C.symm (Pi.single k 1)))=0 := by
    have he : (∑k : J,(if k=j then (0 : ℝ) else -1)*L i (C.symm (Pi.single k 1)))=
        -(∑k : J,if k=j then (0 : ℝ) else L i (C.symm (Pi.single k 1))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    rw [he] at hvSum
    linarith
  have hOther (k : J) (hk : k≠j) : L i (C.symm (Pi.single k 1))=0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k∈Finset.univ) ↦
      show 0≤(if k=j then (0 : ℝ) else L i (C.symm (Pi.single k 1))) from
        by split_ifs <;> first | exact le_rfl | exact hCoeff k)).mp hSumZero k (Finset.mem_univ k)
    simpa only [if_neg hk] using hh
  let a : ℝ := L i (C.symm (Pi.single j 1))
  have hFormula (x : V) : L i x=a*C x j := by
    have he : C x=∑k : J,C x k•Pi.single k 1 := by
      funext k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      simp
    have hx : x=C.symm (∑k : J,C x k•Pi.single k 1) := by rw [← he];simp
    conv_lhs => rw [hx]
    rw [map_sum,map_sum]
    simp only [map_smul,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · exact mul_comm _ _
    · intro k _ hkj
      rw [hOther k hkj,mul_zero]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  have hPos : 0<a := by
    have hNonneg : 0≤a := hCoeff j
    by_contra hn
    have ha0 : a=0 := le_antisymm (not_lt.mp hn) hNonneg
    obtain ⟨w,_,hw⟩ := S.independent_violation i hi
    have h0 : L i p=0 := by rw [hFormula,ha0,zero_mul]
    have hw0 : L i w=0 := by rw [hFormula,ha0,zero_mul]
    linarith
  exact ⟨i,hi,hpi,a,hPos,hFormula⟩

end CannasHarness.Chapter28OrthantSelectedSupports
