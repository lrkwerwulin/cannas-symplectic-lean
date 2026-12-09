import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

/-! The tangent kernel of a regular partial level remains a product in the
Morse–Bott coordinates, with the *same* full normal coordinate. -/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Chapter27PartialLevelKernelProduct

variable {K N W : Type*}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup N] [Module ℝ N]
    [AddCommGroup W] [Module ℝ W]

/-- A split parameter derivative leaves all normal vectors available in
the kernel. The equivalence is explicitly realized by subtracting the
parameter correction `B (L (0,n))`. -/
theorem exists_partialLevelKernelProduct (L : K × N →ₗ[ℝ] W) (B : W →ₗ[ℝ] K)
    (hB : ∀ z : W, L (B z,0) = z) :
    ∃ e : ((L.comp (LinearMap.inl ℝ K N)).ker × N) ≃ₗ[ℝ] L.ker,
      ∀ z, ((e z).val : K × N).2 = z.2 := by
  let A := (L.comp (LinearMap.inl ℝ K N)).ker
  let P : N →ₗ[ℝ] K := B.comp (L.comp (LinearMap.inr ℝ K N))
  have hP (n : N) : L (P n,0) = L (0,n) := hB (L (0,n))
  have hk (k : A) : L (k.val,0) = 0 := k.property
  have hxy (x : K) (y : N) : L (x,y) = L (x,0) + L (0,y) := by
    rw [← map_add]
    congr 1
    simp
  let f : A × N → L.ker := fun z ↦ ⟨(z.1.val-P z.2,z.2),by
    change L (z.1.val-P z.2,z.2) = 0
    rw [hxy]
    have hh : L (z.1.val-P z.2,0) = L (z.1.val,0)-L (P z.2,0) := by
      rw [← map_sub]
      congr 1
      simp
    rw [hh,hk,hP,zero_sub,neg_add_cancel]⟩
  let g : L.ker → A × N := fun z ↦ (⟨z.val.1 + P z.val.2,by
    change L (z.val.1+P z.val.2,0) = 0
    have hh : L (z.val.1+P z.val.2,0) = L (z.val.1,0)+L (P z.val.2,0) := by
      rw [← map_add]
      congr 1
      simp
    rw [hh,hP,← hxy]
    exact z.property⟩,z.val.2)
  let e : (A × N) ≃ₗ[ℝ] L.ker := {
    toFun := f
    invFun := g
    left_inv := by
      intro z
      apply Prod.ext
      · apply Subtype.ext
        change z.1.val - P z.2 + P z.2 = z.1.val
        exact sub_add_cancel _ _
      · rfl
    right_inv := by
      intro z
      apply Subtype.ext
      apply Prod.ext
      · change z.val.1 + P z.val.2 - P z.val.2 = z.val.1
        exact add_sub_cancel_right _ _
      · rfl
    map_add' := by
      intro x y
      apply Subtype.ext
      apply Prod.ext
      · change x.1.val+y.1.val - P (x.2+y.2) = (x.1.val-P x.2)+(y.1.val-P y.2)
        rw [map_add]
        abel
      · rfl
    map_smul' := by
      intro c z
      apply Subtype.ext
      apply Prod.ext
      · change c • z.1.val - P (c • z.2) = c • (z.1.val-P z.2)
        rw [map_smul,smul_sub]
      · rfl }
  exact ⟨e,fun _ ↦ rfl⟩

end CannasHarness.Chapter27PartialLevelKernelProduct
