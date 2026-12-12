import CannasHarness.Chapter12ActualComplexStructureConjugacy
import Mathlib.GroupTheory.GroupAction.Quotient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW08ActualHomogeneous

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Left GL action on J by the actual conjugate A J A⁻¹. -/
def nativeConjugateComplexStructure (A : RealGL V) (J : NativeComplexStructures V) :
    NativeComplexStructures V := by
  refine ⟨A.toLinearMap*J.1*A.symm.toLinearMap,?_⟩
  apply LinearMap.ext
  intro v
  change A (J.1 (A.symm (A (J.1 (A.symm v)))))= -v
  have hJ : J.1 (J.1 (A.symm v))= -(A.symm v) :=
    congrArg (fun L : Module.End ℝ V => L (A.symm v)) J.2
  rw [A.symm_apply_apply,hJ,map_neg,A.apply_symm_apply]

instance nativeConjugateComplexAction : MulAction (RealGL V) (NativeComplexStructures V) where
  smul := nativeConjugateComplexStructure
  one_smul J := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    rfl
  mul_smul A B J := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    rfl

/-- This actual subgroup is identified below with the real restrictions of complex linear
automorphisms for the honest complex scalar action determined by J. -/
def nativeRealComplexLinearGroup (J : NativeComplexStructures V) : Subgroup (RealGL V) :=
  MulAction.stabilizer _ J

theorem nativeRealComplexLinearGroup_mem_iff (J : NativeComplexStructures V) (A : RealGL V) :
    A ∈ nativeRealComplexLinearGroup J ↔ ∀ v : V, A (J.1 v)=J.1 (A v) := by
  change (A•J=J) ↔ _
  constructor
  · intro h v
    have hv := congrArg (fun K : NativeComplexStructures V => K.1 (A v)) h
    change A (J.1 (A.symm (A v)))=J.1 (A v) at hv
    rwa [A.symm_apply_apply] at hv
  · intro h
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change A (J.1 (A.symm v))=J.1 v
    rw [h,A.apply_symm_apply]

theorem nativeRealComplexLinearGroup_exact_complex_lift
    (J : NativeComplexStructures V) (A : RealGL V) :
    letI := nativeComplexStructureModule J
    A ∈ nativeRealComplexLinearGroup J ↔ ∃ C : V≃ₗ[ℂ]V, ∀ v : V, C v=A v := by
  letI := nativeComplexStructureModule J
  rw [nativeRealComplexLinearGroup_mem_iff]
  constructor
  · intro h
    let C : V≃ₗ[ℂ]V := {
      toFun := A
      invFun := A.symm
      left_inv := A.left_inv
      right_inv := A.right_inv
      map_add' := A.map_add
      map_smul' := by
        intro z v
        rw [RingHom.id_apply,nativeComplexStructure_smul J,nativeComplexStructure_smul J,
          map_add,map_smul,map_smul,h v] }
    exact ⟨C,fun _ => rfl⟩
  · rintro ⟨C,hC⟩ v
    have h := C.map_smul Complex.I v
    simpa only [nativeComplexStructure_I_smul J,hC] using h

variable [FiniteDimensional ℝ V]

theorem nativeRealGL_complex_action_transitive (J K : NativeComplexStructures V) :
    ∃ A : RealGL V, A•J=K := by
  obtain ⟨A,h⟩ := nativeComplexStructures_conjugacy J K
  refine ⟨A,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change A (J.1 (A.symm v))=K.1 v
  rw [h,A.apply_symm_apply]

/-- The actual homogeneous quotient GL(V)/GL(V,J), with no supplied transitivity. -/
def nativeComplexStructuresQuotient (J : NativeComplexStructures V) :
    ((RealGL V) ⧸ nativeRealComplexLinearGroup J) ≃ NativeComplexStructures V :=
  (MulAction.orbitEquivQuotientStabilizer (RealGL V) J).symm.trans
    ⟨Subtype.val,fun K => ⟨K,nativeRealGL_complex_action_transitive J K⟩,
      (fun _ => rfl),(fun _ => rfl)⟩

theorem nativeComplexStructuresQuotient_apply_mk
    (J : NativeComplexStructures V) (A : RealGL V) (v : V) :
    (nativeComplexStructuresQuotient J
      (QuotientGroup.mk A : ((RealGL V) ⧸ nativeRealComplexLinearGroup J))).1 v =
        A (J.1 (A.symm v)) := rfl

#print axioms nativeRealComplexLinearGroup_exact_complex_lift
#print axioms nativeRealGL_complex_action_transitive
#print axioms nativeComplexStructuresQuotient
end CannasHarness.Smooth.HW08ActualHomogeneous
