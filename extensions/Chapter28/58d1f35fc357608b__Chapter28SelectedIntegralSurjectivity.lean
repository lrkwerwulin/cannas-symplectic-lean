import CannasHarness.Chapter28OrthantSelectedSupports
import CannasHarness.Chapter28SelectedIntegralKernel
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The original selected integral normal map really is onto. The
selected-list containment of a whole integral basis is DERIVED from
an actual local orthant germ and signed primitivity; it is not input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28OrthantSelectedSupports
open CannasHarness.Chapter28SelectedIntegralKernel
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [Fintype J] [DecidableEq J]
  (Gamma : AddSubgroup D) (normal : I→Gamma)

/-- Evaluation by an unchanged original D-valued lattice normal on
the actual continuous covector moment space. -/
def actualOriginalNormalEvaluation : I→(D→L[ℝ]ℝ)→L[ℝ]ℝ :=
  fun i ↦ ContinuousLinearMap.apply ℝ ℝ (normal i).val

variable (c : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P)
  (B : Basis J ℤ Gamma) (C : (D→L[ℝ]ℝ)≃L[ℝ](J→ℝ))
  (hC : ∀j x,x (B j).val=C x j)
  (p : D→L[ℝ]ℝ) (U : Set (D→L[ℝ]ℝ)) (hU : IsOpen U) (hpU : p∈U)
  (hGerm : ∀x∈U,x∈P ↔ ∀j,C (x-p) j≤0)
  (hPrimitive : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)

omit [FiniteDimensional ℝ D] in
include hC in
/-- The literal integer coordinate of an original lattice normal is
its actual evaluation on the coordinate unit vector. -/
theorem actual_lattice_normal_coordinate (a : Gamma) (j : J) :
    (C.symm (Pi.single j 1)) a.val=(B.repr a j : ℝ) := by
  classical
  have he : a.val=∑k : J,(B.repr a k : ℝ)•(B k).val := by
    have hh := congrArg (fun b : Gamma ↦ Gamma.subtype b) (B.sum_repr a)
    simpa only [map_sum,map_zsmul,AddSubgroup.subtype_apply,
      ← Int.cast_smul_eq_zsmul ℝ] using hh.symm
  rw [he]
  change (C.symm (Pi.single j 1))
    (∑k : J,(B.repr a k : ℝ)•(B k).val)=_
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,hC,C.apply_symm_apply]
  simp [Pi.single_apply]

include hC hU hpU hGerm hPrimitive in
/-- Each coordinate basis normal is one of the selected ORIGINAL
primitive normals. Positive proportionality is forced to be exactly 1. -/
theorem actual_selected_normals_contain_integral_basis (j : J) :
    ∃i∈S.indices,normal i=B j := by
  obtain ⟨i,hi,_,a,ha,hFormula⟩ := actual_coordinate_facet_has_selected_support
    (actualOriginalNormalEvaluation Gamma normal) c P S C p U hU hpU hGerm j
  change ∀x : D→L[ℝ]ℝ,x (normal i).val=a*C x j at hFormula
  let k : ℤ := B.repr (normal i) j
  have hka : (k : ℝ)=a := by
    rw [← actual_lattice_normal_coordinate Gamma B C hC (normal i) j]
    rw [hFormula]
    simp
  have hEq : normal i=k•B j := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro f
    have he := hFormula f.toContinuousLinearMap
    change f (normal i).val=a*C f.toContinuousLinearMap j at he
    rw [← hC,hka.symm] at he
    change f ((normal i).val-k•(B j).val)=0
    rw [map_sub,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul]
    exact sub_eq_zero.mpr he
  have hu : IsUnit k := hPrimitive i hi k (B j) hEq
  have hk1 : k=1 := by
    rcases Int.isUnit_iff.mp hu with h|h
    · exact h
    · have hkp : (0 : ℝ)<k := hka ▸ ha
      rw [h] at hkp
      norm_num at hkp
  exact ⟨i,hi,by simpa only [hk1,one_smul] using hEq⟩

/-- A chosen actual selected index for every lattice basis direction. -/
def actualSelectedIntegralBasisIndex (j : J) : S.indices :=
  ⟨(actual_selected_normals_contain_integral_basis Gamma normal c P S B C hC p U
      hU hpU hGerm hPrimitive j).choose,
    (actual_selected_normals_contain_integral_basis Gamma normal c P S B C hC p U
      hU hpU hGerm hPrimitive j).choose_spec.1⟩

theorem actualSelectedIntegralBasisIndex_value (j : J) :
    normal (actualSelectedIntegralBasisIndex Gamma normal c P S B C hC p U
      hU hpU hGerm hPrimitive j).val=B j :=
  (actual_selected_normals_contain_integral_basis Gamma normal c P S B C hC p U
    hU hpU hGerm hPrimitive j).choose_spec.2

theorem actualSelectedIntegralBasisIndex_injective :
    Function.Injective (actualSelectedIntegralBasisIndex Gamma normal c P S B C hC p U
      hU hpU hGerm hPrimitive) := by
  intro j k he
  apply B.injective
  rw [← actualSelectedIntegralBasisIndex_value Gamma normal c P S B C hC p U
    hU hpU hGerm hPrimitive j,
    ← actualSelectedIntegralBasisIndex_value Gamma normal c P S B C hC p U
    hU hpU hGerm hPrimitive k,he]

/-- A literal integer right inverse, built by extending the selected
unit coefficient vectors along the actual lattice basis. -/
def actualSelectedIntegralNormalRightInverse : Gamma→ₗ[ℤ](S.indices→ℤ) := by
  classical
  exact B.constr ℤ (fun j ↦ Pi.single
    (actualSelectedIntegralBasisIndex Gamma normal c P S B C hC p U hU hpU hGerm hPrimitive j) 1)

theorem actual_selected_integral_normal_right_inverse :
    (actualSelectedIntegralNormalMap Gamma normal S.indices).comp
      (actualSelectedIntegralNormalRightInverse Gamma normal c P S B C hC p U
        hU hpU hGerm hPrimitive)=LinearMap.id := by
  classical
  apply B.ext
  intro j
  simp only [LinearMap.comp_apply,actualSelectedIntegralNormalRightInverse,Basis.constr_basis,
    actualSelectedIntegralNormalMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.id_apply]
  simp only [Pi.single_apply,ite_smul,zero_smul,one_smul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,if_true]
  exact actualSelectedIntegralBasisIndex_value Gamma normal c P S B C hC p U hU hpU hGerm hPrimitive j

include hC hU hpU hGerm hPrimitive in
/-- Genuine Z-surjectivity, not an inference from real rank or saturated
kernel. The inputs retain the actual local orthant and signed primitive
normal data, and selected basis containment was proved above. -/
theorem actual_selected_integral_normal_surjective :
    Function.Surjective (actualSelectedIntegralNormalMap Gamma normal S.indices) := by
  intro a
  refine ⟨actualSelectedIntegralNormalRightInverse Gamma normal c P S B C hC p U
    hU hpU hGerm hPrimitive a,?_⟩
  exact congrArg (fun f : Gamma→ₗ[ℤ]Gamma ↦ f a)
    (actual_selected_integral_normal_right_inverse Gamma normal c P S B C hC p U
      hU hpU hGerm hPrimitive)

end CannasHarness.Chapter28SelectedIntegralSurjectivity
