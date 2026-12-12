import CannasHarness.Chapter12ActualHW08ComplexHomogeneous
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Module CannasHarness.Smooth.HW08ActualHomogeneous
namespace RawCannasHomework8_1Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def BookComplexStructures (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  {J : V→ₗ[ℝ]V // ∀ v : V, J (J v)= -v}

def literalComplexToNative : BookComplexStructures V ≃ NativeComplexStructures V where
  toFun J := ⟨J.1,LinearMap.ext J.2⟩
  invFun J := ⟨J.1,fun v => congrArg (fun f : Module.End ℝ V => f v) J.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_homework8_1_complex_structure_quotient (J : BookComplexStructures V) :
    ∃ H : Subgroup (V≃ₗ[ℝ]V),
      (∀ A : V≃ₗ[ℝ]V, A∈H ↔ ∀ v : V, A (J.1 v)=J.1 (A v)) ∧
      ∃ F : ((V≃ₗ[ℝ]V) ⧸ H) ≃ BookComplexStructures V,
        ∀ (A : V≃ₗ[ℝ]V) (v : V),
          (F (QuotientGroup.mk A)).1 v=A (J.1 (A.symm v)) := by
  let J' := literalComplexToNative J
  refine ⟨nativeRealComplexLinearGroup J',
    (fun A => nativeRealComplexLinearGroup_mem_iff J' A),?_⟩
  refine ⟨(nativeComplexStructuresQuotient J').trans literalComplexToNative.symm,?_⟩
  intro A v
  exact nativeComplexStructuresQuotient_apply_mk J' A v

#print axioms raw_homework8_1_complex_structure_quotient
end RawCannasHomework8_1Complex
