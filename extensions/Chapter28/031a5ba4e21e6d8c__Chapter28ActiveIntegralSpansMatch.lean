import CannasHarness.Chapter28PositiveIntegralBasisTransition
import Mathlib.LinearAlgebra.Basis.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter28ActiveIntegralSpansMatch
open CannasHarness.Chapter28PositiveIntegralBasisTransition

variable {I J I' J' E:Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [AddCommGroup E]

/-- Free coefficients zero implies membership in the actual integral
active span, not merely membership in its real extension. -/
theorem mem_integral_marked_active_span_of_free_zero
    (B:Basis (I⊕J) ℤ E) (u:E) (hF:∀j:J,B.repr u (Sum.inr j)=0) :
    u∈Submodule.span ℤ (range (fun i:I↦B (Sum.inl i))) := by
  rw [←B.sum_repr u]
  apply Submodule.sum_mem
  intro k _
  cases k with
  | inl i => exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  | inr j => rw [hF,zero_smul]; exact (Submodule.span ℤ (range (fun i:I↦B (Sum.inl i)))).zero_mem

omit [Fintype I] [Fintype J] in
/-- The original ambient integer coefficient of a vector in the active
span really is the corresponding coefficient of the restricted basis. -/
theorem integralActiveBasis_repr_matches_ambient
    (B:Basis (I⊕J) ℤ E) (S:Submodule ℤ E) (C:Basis I ℤ S)
    (hC:∀i:I,(C i:E)=B (Sum.inl i)) (u:S) (i:I) :
    C.repr u i=B.repr u.val (Sum.inl i) := by
  classical
  have h : C.coord i=(B.coord (Sum.inl i)).comp S.subtype := C.ext (fun j↦by
    change C.repr (C j) i=B.repr (C j:E) (Sum.inl i)
    rw [hC,C.repr_self_apply,B.repr_self_apply]
    simp)
  exact LinearMap.congr_fun h u

/-- Two independent original full integral bases with nonnegative
mutual active coefficients and vanishing free coefficients have
identical literal active integer columns up to permutation. Equality
of their integral active submodules is built, not a premise; real
positive proportionality by itself would not suffice. -/
theorem actualMarkedActiveIntegralColumns_same
    (B:Basis (I⊕J) ℤ E) (D:Basis (I'⊕J') ℤ E)
    (h₀F:∀(i':I')(j:J),B.repr (D (Sum.inl i')) (Sum.inr j)=0)
    (h₁F:∀(i:I)(j':J'),D.repr (B (Sum.inl i)) (Sum.inr j')=0)
    (h₀:∀(i:I)(i':I'),0≤B.repr (D (Sum.inl i')) (Sum.inl i))
    (h₁:∀(i':I')(i:I),0≤D.repr (B (Sum.inl i)) (Sum.inl i')) :
    ∃ e:I'≃I,∀i':I',D (Sum.inl i')=B (Sum.inl (e i')) := by
  classical
  let u : I→E := fun i↦B (Sum.inl i)
  let v : I'→E := fun i↦D (Sum.inl i)
  let S := Submodule.span ℤ (range u)
  let T := Submodule.span ℤ (range v)
  have hST : S=T := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨i,hi⟩:=hx
      rw [←hi]
      exact mem_integral_marked_active_span_of_free_zero D (u i) (h₁F i)
    · apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨i,hi⟩:=hx
      rw [←hi]
      exact mem_integral_marked_active_span_of_free_zero B (v i) (h₀F i)
  letI : Module ℤ S := S.module
  letI : Module ℤ T := T.module
  let Bu : Basis I ℤ S := Basis.span (B.linearIndependent.comp Sum.inl Sum.inl_injective)
  let Dv : Basis I' ℤ T := Basis.span (D.linearIndependent.comp Sum.inl Sum.inl_injective)
  let D' := Dv.map (LinearEquiv.ofEq T S hST.symm)
  have hV (i:I') : (D' i:E)=D (Sum.inl i) := by
    change ((LinearEquiv.ofEq T S hST.symm (Dv i)):E)=D (Sum.inl i)
    exact Basis.coe_span_apply _ i
  have hU (i:I) : (Bu i:E)=B (Sum.inl i) := Basis.coe_span_apply _ i
  have rB (i:I) (j:I') : 0≤Bu.repr (D' j) i := by
    rw [integralActiveBasis_repr_matches_ambient B S Bu hU,hV]
    exact h₀ i j
  have rD (j:I') (i:I) : 0≤D'.repr (Bu i) j := by
    rw [integralActiveBasis_repr_matches_ambient D S D' hV,hU]
    exact h₁ j i
  obtain ⟨e,he⟩ := positiveIntegralBasis_exact_reindex Bu D' rB rD
  refine ⟨e,fun j↦?_⟩
  exact (hV j).symm.trans ((congrArg Subtype.val (he j)).trans (hU (e j)))

#print axioms mem_integral_marked_active_span_of_free_zero
#print axioms actualMarkedActiveIntegralColumns_same
end CannasHarness.Chapter28ActiveIntegralSpansMatch
