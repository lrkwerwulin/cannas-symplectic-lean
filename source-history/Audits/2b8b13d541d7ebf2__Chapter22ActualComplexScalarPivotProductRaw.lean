import CannasHarness.Chapter22ActualComplexScalarPivotProduct

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace CannasHarness.RAW.Chapter22ActualComplexScalarPivotProduct

open CannasHarness.Chapter22ActualComplexScalarPivotProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => ι → ℂ
local notation "CJ" => 𝓘(ℂ,ℂ)

theorem raw_original_complex_pivot_total_space_smooth_product (i : ι) :
    ∃ e : pivotVectorOpen i ≃ₘ⟮𝓘(ℂ,V),(CJ).prod 𝓘(ℂ,PivotResidual i)⟯
        (nonzeroScalarOpen × PivotResidual i),
      (∀ v : pivotVectorOpen i, (e v).1.val = v.val i ∧
        ∀ j : {j : ι // j ≠ i}, (e v).2 j = v.val j.val / v.val i) ∧
      (∀ (z : nonzeroScalarOpen) (r : PivotResidual i) (j : ι),
        (e.symm (z,r)).val j = z.val * (if h : j = i then 1 else r ⟨j,h⟩)) ∧
      (∀ (a : ℂˣ) (v : pivotVectorOpen i), (e (unitOnPivot i a v)).1.val = (a : ℂ) * (e v).1.val ∧
        (e (unitOnPivot i a v)).2 = (e v).2) ∧
      (∀ v w : pivotVectorOpen i, (e v).2 = (e w).2 ↔ ∃! a : ℂˣ, unitOnPivot i a v = w) := by
  refine ⟨actualComplexPivotDiffeomorph i,?_,?_,?_,actualComplexPivot_same_residual_iff_unique_unit i⟩
  · intro v
    exact ⟨rfl,fun _ => rfl⟩
  · intro z r j
    rfl
  · intro a v
    rw [actualComplexPivotDiffeomorph_equivariant]
    exact ⟨rfl,rfl⟩

#print axioms raw_original_complex_pivot_total_space_smooth_product

end CannasHarness.RAW.Chapter22ActualComplexScalarPivotProduct
