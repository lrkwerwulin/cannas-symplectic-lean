import CannasHarness.CodexAIGCChapter30NativeCartanComplexTensor
import CannasHarness.CodexAIGCChapter30NativeCartanComplexRetract

/-! The genuine total grading on the complex polynomial tensor,
identified with scalar extension of the real total grading. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open scoped Polynomial TensorProduct
open TensorProduct

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Span of actual monomial tensors of total degree j. In each generator,
the form coefficient has degree j−2n and the polynomial has exponent n. -/
def complexTensorGrade (g : ℤ → Submodule ℝ V) (j : ℤ) :
    Submodule ℂ (Polynomial ℂ ⊗[ℝ] V) :=
  Submodule.span ℂ {z | ∃ (n : ℕ) (c : ℂ) (v : V),
    v ∈ g (j - 2*(n:ℤ)) ∧ z = Polynomial.monomial n c ⊗ₜ[ℝ] v}

theorem complexTensorGrade_monomial_mem (g : ℤ → Submodule ℝ V) (j : ℤ)
    (n : ℕ) (c : ℂ) (v : V) (h : v ∈ g (j - 2*(n:ℤ))) :
    Polynomial.monomial n c ⊗ₜ[ℝ] v ∈ complexTensorGrade g j :=
  Submodule.subset_span ⟨n,c,v,h,rfl⟩

/-- Complexification of the real finite homogeneous coefficients is
exactly the actual homogeneous span in the textbook tensor. -/
theorem complexTensorGrade_eq_baseChange (g : ℤ → Submodule ℝ V) (j : ℤ) :
    complexTensorGrade g j =
      ((polyGrade g j).baseChange ℂ).map
        (complexCartanBaseChangeEquiv (V := V)).toLinearMap := by
  let L := complexCartanBaseChangeEquiv (V := V)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,c,v,hv,rfl⟩
    exact ⟨c ⊗ₜ[ℝ] Finsupp.single n v,
      Submodule.tmul_mem_baseChange_of_mem c (single_mem_polyGrade g j n v hv),
      complexCartanBaseChange_mono c n v⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨l,rfl⟩ := hx
    induction l using TensorProduct.induction_on with
    | zero =>
      rw [map_zero,map_zero]
      exact Submodule.zero_mem _
    | add u v hu hv =>
      rw [map_add,map_add]
      exact Submodule.add_mem _ hu hv
    | tmul c p =>
      rw [LinearMap.baseChange_tmul]
      let fs : PolyCoeff V := p.val
      change L (c ⊗ₜ[ℝ] fs) ∈ complexTensorGrade g j
      have hF : L (c ⊗ₜ[ℝ] fs) =
          ∑ i ∈ fs.support, L (c ⊗ₜ[ℝ] Finsupp.single i (fs i)) := by
        conv_lhs => rw [← Finsupp.sum_single fs, Finsupp.sum, tmul_sum, map_sum]
      rw [hF]
      apply Submodule.sum_mem
      intro i _
      change complexCartanBaseChangeEquiv (c ⊗ₜ[ℝ] Finsupp.single i (fs i)) ∈ complexTensorGrade g j
      rw [complexCartanBaseChange_mono]
      exact complexTensorGrade_monomial_mem g j i c (fs i) (p.property i)

theorem complexTensorGrade_baseChange_iff (g : ℤ → Submodule ℝ V) (j : ℤ)
    (p : ℂ ⊗[ℝ] PolyCoeff V) :
    complexCartanBaseChangeEquiv p ∈ complexTensorGrade g j ↔ p ∈ (polyGrade g j).baseChange ℂ := by
  rw [complexTensorGrade_eq_baseChange]
  constructor
  · rintro ⟨q,hq,he⟩
    have hp : q = p := (complexCartanBaseChangeEquiv (V := V)).injective he
    rwa [hp] at hq
  · intro hp
    exact ⟨p,hp,rfl⟩

/-- Complexification of a real form-degree submodule also has its literal
span by complex scalar tensors. -/
theorem complexified_formDegree_span (g : Submodule ℝ V) :
    g.baseChange ℂ =
      Submodule.span ℂ { z | ∃ (c : ℂ) (v : V), v ∈ g ∧ z = c ⊗ₜ[ℝ] v } := by
  apply le_antisymm
  · intro x hx
    obtain ⟨z,rfl⟩ := hx
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | tmul c v =>
      rw [LinearMap.baseChange_tmul]
      exact Submodule.subset_span ⟨c,v.val,v.property,rfl⟩
  · exact Submodule.span_le.mpr (by
      rintro _ ⟨c,v,hv,rfl⟩
      exact Submodule.tmul_mem_baseChange_of_mem c hv)

end CannasHarness.Smooth.Ch30CartanPrincipal
