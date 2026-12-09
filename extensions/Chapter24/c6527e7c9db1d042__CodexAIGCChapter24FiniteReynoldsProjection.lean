import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Real.Basic

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace CannasHarness.Smooth.Ch24FiniteSlice

section
variable {H V : Type*} [Group H] [Fintype H] [AddCommGroup V] [Module ℝ V]
variable (A : H → V →ₗ[ℝ] V) {O : Submodule ℝ V} (P : V →ₗ[ℝ] O)

/-- Average an orbit-direction retraction over the finite stabilizer.
The target is the original orbit subspace, whose points are fixed. -/
def reynoldsRetraction : V →ₗ[ℝ] O :=
  (Fintype.card H : ℝ)⁻¹ • ∑ g : H, P.comp (A g)

omit [Group H] in
theorem reynoldsRetraction_apply (x : V) :
    reynoldsRetraction A P x = (Fintype.card H : ℝ)⁻¹ • ∑ g : H, P (A g x) := by
  simp [reynoldsRetraction,LinearMap.sum_apply]

theorem reynoldsRetraction_invariant
    (hMul : ∀ g h x, A (g*h) x = A g (A h x)) (h : H) (x : V) :
    reynoldsRetraction A P (A h x) = reynoldsRetraction A P x := by
  rw [reynoldsRetraction_apply,reynoldsRetraction_apply]
  have hsum : (∑ g : H, P (A g (A h x))) = ∑ g : H, P (A g x) := by
    simp only [← hMul]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun g ↦ P (A g x))
  rw [hsum]

theorem reynoldsRetraction_is_retraction
    (hFix : ∀ (g : H) (x : O), A g x.val = x.val)
    (hP : ∀ x : O, P x.val = x) (x : O) :
    reynoldsRetraction A P x.val = x := by
  rw [reynoldsRetraction_apply]
  simp only [hFix,hP,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

/-- This is the real invariant and complementary slice-direction subspace,
obtained as the kernel of an explicit averaged retraction; no nonlinear
slice is used in its construction. -/
theorem exists_finiteInvariantComplement (O : Submodule ℝ V)
    (hOne : ∀ x, A 1 x = x)
    (hMul : ∀ g h x, A (g*h) x = A g (A h x))
    (hFix : ∀ (g : H) (x : O), A g x.val = x.val) :
    ∃ N : Submodule ℝ V, IsCompl O N ∧ ∀ g : H, N.map (A g) = N := by
  obtain ⟨B,hB⟩ := O.exists_isCompl
  let P₀ := O.projectionOnto B hB
  let Q := reynoldsRetraction A P₀
  have hQ : ∀ x : O, Q x.val = x :=
    reynoldsRetraction_is_retraction A P₀ hFix (fun x ↦ Submodule.projectionOnto_apply_left hB x)
  refine ⟨Q.ker,LinearMap.isCompl_of_proj hQ,?_⟩
  intro g
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change Q (A g x) = 0
    exact (reynoldsRetraction_invariant A P₀ hMul g x).trans hx
  · intro y hy
    let x := A g⁻¹ y
    have hx : x ∈ Q.ker :=
      (reynoldsRetraction_invariant A P₀ hMul g⁻¹ y).trans hy
    refine ⟨x,hx,?_⟩
    change A g (A g⁻¹ y) = y
    rw [← hMul,mul_inv_cancel,hOne]

end

end CannasHarness.Smooth.Ch24FiniteSlice
