import CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv
import CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualSymplecticSliceChoiceInvariant
open CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv
open CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (U P W W' : Submodule ℝ E)
  (hW : U⊔W=P) (hW' : U⊔W'=P) (hD : Disjoint U W) (hD' : Disjoint U W')
local notation "C" => actualSameOrbitTransverseSliceEquiv U P W hW hW' hD hD'

variable {G : Type} [Group G]

/-- The canonical quotient comparison intertwines the actual
representations on the two DIFFERENT original invariant subspaces.
The ambient derivative action and actual orbit summand are the same. -/
theorem actualSameOrbitTransverseSliceEquiv_intertwines
    (ρ : G→*(E≃L[ℝ]E))
    (hUρ : ∀ (g : G)(u : E),u∈U→ρ g u∈U)
    (hWρ : ∀ (g : G)(w : W),ρ g w.val∈W)
    (hWρ' : ∀ (g : G)(w : W'),ρ g w.val∈W')
    (g : G) (w : W) :
    C (actualRestrictedLinearNormalRep ρ W hWρ g w)=
      actualRestrictedLinearNormalRep ρ W' hWρ' g (C w) := by
  symm
  apply actualSameOrbitTransverseSliceEquiv_unique U P W hW hW' hD hD'
  change ρ g (C w).val-ρ g w.val∈U
  rw [←map_sub]
  exact hUρ g _ (actualSameOrbitTransverseSliceEquiv_diff_mem U P W hW hW' hD hD' w)

section Form
variable (B : BilinForm ℝ E) (hB : B.IsAlt)
variable (hP : P=B.orthogonal U)

include hP hB in
/-- Replacing an actual invariant complement in the exact original
symplectic orthogonal preserves its entire original alternating
two-tensor. The differences are actual orbit tangent vectors and
vanish upon pairing with the whole orthogonal. -/
theorem actualSameOrbitTransverseSliceEquiv_preserves_form (w v : W) :
    B (C w).val (C v).val=B w.val v.val := by
  let du : E := (C w).val-w.val
  let dv : E := (C v).val-v.val
  have hu : du∈U := actualSameOrbitTransverseSliceEquiv_diff_mem U P W hW hW' hD hD' w
  have hv : dv∈U := actualSameOrbitTransverseSliceEquiv_diff_mem U P W hW hW' hD hD' v
  have hWle : W≤P := hW ▸ le_sup_right
  have hWle' : W'≤P := hW' ▸ le_sup_right
  have h₀ : w.val∈B.orthogonal U := (le_of_eq hP) (hWle w.property)
  have h₁ : (C v).val∈B.orthogonal U := (le_of_eq hP) (hWle' (C v).property)
  have hU : B du (C v).val=0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp h₁) du hu
  have hV₀ : B dv w.val=0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp h₀) dv hv
  have hV : B w.val dv=0 := by
    rw [←hB.neg_eq dv w.val,hV₀,neg_zero]
  have hEq₁ : (C w).val=w.val+du := by change (C w).val=w.val+((C w).val-w.val);abel
  have hEq₂ : (C v).val=v.val+dv := by change (C v).val=v.val+((C v).val-v.val);abel
  calc
    _=B (w.val+du) (C v).val := congrArg (fun x↦B x (C v).val) hEq₁
    _=B w.val (C v).val := by simp only [map_add,LinearMap.add_apply,hU,add_zero]
    _=B w.val (v.val+dv) := congrArg (B w.val) hEq₂
    _=_ := by simp only [map_add,hV,add_zero]

end Form
end CannasHarness.Chapter28ActualSymplecticSliceChoiceInvariant
