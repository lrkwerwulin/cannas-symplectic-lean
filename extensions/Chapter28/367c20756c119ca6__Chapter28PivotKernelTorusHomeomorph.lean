import CannasHarness.Chapter28IntegerTorusKernel
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Explicit integral pivot splitting of the ACTUAL monomial kernel.
The inverse uses literal signed powers, and topology is the unchanged
subgroup/product topology. Generic pivots are explicit hypotheses;
original geometric wrappers must DERIVE them, not assume them. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace CannasHarness.Chapter28PivotKernelTorusHomeomorph
open CannasHarness.Chapter28IntegerTorusKernel
variable {J K C : Type*} [Fintype C]
  (A : J→K→ℤ) (e : K⊕C≃J)

/-- All missing pivot phases are CONSTRUCTED from the free phases. -/
def pivotTorusFill (u : C→Circle) (j : J) : Circle :=
  Sum.elim (fun k↦(∏c : C,u c^(A (e (Sum.inr c)) k))⁻¹) u (e.symm j)

theorem pivotTorusFill_pivot (u : C→Circle) (k : K) :
    pivotTorusFill A e u (e (Sum.inl k))=(∏c : C,u c^(A (e (Sum.inr c)) k))⁻¹ := by
  simp only [pivotTorusFill,Equiv.symm_apply_apply,Sum.elim_inl]

theorem pivotTorusFill_free (u : C→Circle) (c : C) :
    pivotTorusFill A e u (e (Sum.inr c))=u c := by
  simp only [pivotTorusFill,Equiv.symm_apply_apply,Sum.elim_inr]

/-- Native continuous signed-power reconstruction, not merely a set
bijection between a chosen torus and a supplied kernel witness. -/
theorem pivotTorusFill_continuous : Continuous (pivotTorusFill A e) := by
  classical
  apply continuous_pi
  intro j
  obtain ⟨k|c,h⟩ := e.surjective j
  · subst j
    simp_rw [pivotTorusFill_pivot]
    exact (continuous_finsetProd Finset.univ (fun c _↦(continuous_apply c).zpow (A (e (Sum.inr c)) k))).inv
  · subst j
    simp_rw [pivotTorusFill_free]
    exact continuous_apply c

variable [Fintype J] [Fintype K] [DecidableEq K]
  (hPivot : ∀k l,A (e (Sum.inl k)) l=if k=l then 1 else 0)

include hPivot in
/-- Exact monomial factorization separating all pivot coordinates. -/
theorem pivotTorusMap_factor (z : J→Circle) (k : K) :
    literalIntegerTorusMap A z k=z (e (Sum.inl k))*(∏c : C,z (e (Sum.inr c))^(A (e (Sum.inr c)) k)) := by
  classical
  change (∏j,z j^(A j k))=_
  rw [← e.prod_comp (fun j↦z j^(A j k)),Fintype.prod_sum_type]
  congr 1
  simp [hPivot]

include hPivot in
theorem pivotTorusFill_kernel (u : C→Circle) :
    literalIntegerTorusMap A (pivotTorusFill A e u)=1 := by
  funext k
  rw [pivotTorusMap_factor A e hPivot,pivotTorusFill_pivot]
  simp only [pivotTorusFill_free,inv_mul_cancel]
  rfl

/-- The ACTUAL subgroup is continuously group-isomorphic to its
literal free-coordinate Circle product; both inverse maps are proved. -/
def pivotKernelTorusHomeomorph : (literalIntegerTorusMap A).ker≃ₜ*(C→Circle) where
  toFun z c := z.val (e (Sum.inr c))
  invFun u := ⟨pivotTorusFill A e u,pivotTorusFill_kernel A e hPivot u⟩
  left_inv z := by
    apply Subtype.ext
    funext j
    obtain ⟨k|c,h⟩ := e.surjective j
    · subst j
      change pivotTorusFill A e (fun c↦z.val (e (Sum.inr c))) (e (Sum.inl k))=z.val (e (Sum.inl k))
      rw [pivotTorusFill_pivot]
      have hz := congrFun z.property k
      rw [pivotTorusMap_factor A e hPivot] at hz
      exact (eq_inv_of_mul_eq_one_left hz).symm
    · subst j
      exact pivotTorusFill_free A e _ c
  right_inv u := by
    funext c
    exact pivotTorusFill_free A e u c
  map_mul' z w := rfl
  continuous_toFun := continuous_pi (fun c↦(continuous_apply (e (Sum.inr c))).comp continuous_subtype_val)
  continuous_invFun := (pivotTorusFill_continuous A e).subtype_mk _

theorem pivotKernelTorusHomeomorph_forward
    (z : (literalIntegerTorusMap A).ker) (c : C) :
    pivotKernelTorusHomeomorph A e hPivot z c=z.val (e (Sum.inr c)) := rfl

theorem pivotKernelTorusHomeomorph_inverse_value (u : C→Circle) :
    ((pivotKernelTorusHomeomorph A e hPivot).symm u).val=pivotTorusFill A e u := rfl

end CannasHarness.Chapter28PivotKernelTorusHomeomorph
