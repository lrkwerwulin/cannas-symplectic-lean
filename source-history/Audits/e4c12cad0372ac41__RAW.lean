import CannasHarness.Chapter12ActualHW08SymplecticHomogeneous
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Module CannasHarness.Smooth.HW08ActualHomogeneous
namespace RawCannasHomework8_1Symplectic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def BookSymplecticForms (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  {B : LinearMap.BilinForm ℝ V // (∀ x : V, B x x=0) ∧
    (∀ x : V, (∀ y : V, B x y=0) → x=0) ∧
    (∀ y : V, (∀ x : V, B x y=0) → y=0)}

def literalSymplecticToNative : BookSymplecticForms V ≃ NativeSymplecticForms V where
  toFun B := ⟨B.1,⟨B.2.1,⟨B.2.2.1,B.2.2.2⟩⟩⟩
  invFun B := ⟨B.1,⟨B.2.1,B.2.2.1,B.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_homework8_1_symplectic_form_quotient (Ω : BookSymplecticForms V) :
    ∃ H : Subgroup (V≃ₗ[ℝ]V),
      (∀ A : V≃ₗ[ℝ]V, A∈H ↔ ∀ x y : V, Ω.1 (A x) (A y)=Ω.1 x y) ∧
      ∃ F : ((V≃ₗ[ℝ]V) ⧸ H) ≃ BookSymplecticForms V,
        ∀ (A : V≃ₗ[ℝ]V) (x y : V),
          (F (QuotientGroup.mk A)).1 x y=Ω.1 (A.symm x) (A.symm y) := by
  let B := literalSymplecticToNative Ω
  refine ⟨nativeRealSymplecticGroup B,(fun A => nativeRealSymplecticGroup_mem_iff B A),?_⟩
  refine ⟨(nativeSymplecticFormsQuotient B).trans literalSymplecticToNative.symm,?_⟩
  intro A x y
  exact nativeSymplecticFormsQuotient_apply_mk B A x y

#print axioms raw_homework8_1_symplectic_form_quotient
end RawCannasHomework8_1Symplectic
