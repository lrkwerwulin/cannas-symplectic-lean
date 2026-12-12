import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Exact linear splitting of a finite-dimensional derivative by its
literal kernel and image. The horizontal derivative is the identity
rather than an assumed projection in the final constant-rank chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CannasHarness.Smooth.Ch22HW17.ConstantRank

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

theorem actualLinearDerivativeSplitting (A : E →L[ℝ] Z) :
    ∃ C : Submodule ℝ Z, IsCompl (LinearMap.range A.toLinearMap) C ∧
      ∃ s : (LinearMap.ker A.toLinearMap × LinearMap.range A.toLinearMap) ≃L[ℝ] E,
      ∃ t : Z ≃L[ℝ] (LinearMap.range A.toLinearMap × C),
        ∀ p, t (A (s p)) = (p.2,0) := by
  let B := A.toLinearMap
  let N := LinearMap.ker B
  let R := LinearMap.range B
  obtain ⟨P,hP⟩ := Submodule.exists_isCompl N
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl R
  let j : P ≃ₗ[ℝ] R := (N.quotientEquivOfIsCompl P hP).symm.trans B.quotKerEquivRange
  have hj (p : P) : (j p).val = A p.val := by
    have h : (N.quotientEquivOfIsCompl P hP).symm p = Submodule.Quotient.mk p.val := rfl
    change (B.quotKerEquivRange ((N.quotientEquivOfIsCompl P hP).symm p)).val = _
    rw [h]
    exact B.quotKerEquivRange_apply_mk p.val
  let S : (N × R) ≃ₗ[ℝ] E :=
    ((LinearEquiv.refl ℝ N).prodCongr j.symm).trans (N.prodEquivOfIsCompl P hP)
  let T : Z ≃ₗ[ℝ] (R × C) := (R.prodEquivOfIsCompl C hC).symm
  let s : (N × R) ≃L[ℝ] E := LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := N × R) (F := E) S
  let t : Z ≃L[ℝ] (R × C) := LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := Z) (F := R × C) T
  refine ⟨C,hC,s,t,?_⟩
  intro p
  have hA0 : A p.1.val = 0 := LinearMap.mem_ker.mp p.1.property
  have hA1 : A (j.symm p.2).val = p.2.val := by
    rw [← hj,LinearEquiv.apply_symm_apply]
  change T (A (p.1.val + (j.symm p.2).val)) = (p.2,0)
  rw [map_add,hA0,hA1,zero_add]
  exact Submodule.prodEquivOfIsCompl_symm_apply_left R C hC p.2

end CannasHarness.Smooth.Ch22HW17.ConstantRank

#print axioms CannasHarness.Smooth.Ch22HW17.ConstantRank.actualLinearDerivativeSplitting
