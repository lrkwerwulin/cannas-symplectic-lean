import CannasHarness.Chapter12ActualSymplecticFormTransitivity
import Mathlib.GroupTheory.GroupAction.Quotient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW08ActualHomogeneous

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- The literal space Ω(V) of symplectic forms in the exercise. -/
def NativeSymplecticForms (V : Type u) [AddCommGroup V] [Module ℝ V] :=
  {B : LinearMap.BilinForm ℝ V // B.IsAlt ∧ B.Nondegenerate}

/-- Inverse pullback, so pullback is presented as a left GL action on the original forms. -/
def nativeInversePullbackSymplecticForm (A : V≃ₗ[ℝ]V) (B : NativeSymplecticForms V) :
    NativeSymplecticForms V :=
  ⟨B.1.congr A,⟨fun v => B.2.1 (A.symm v),B.2.2.congr A⟩⟩

instance nativeInversePullbackSymplecticAction :
    MulAction (V≃ₗ[ℝ]V) (NativeSymplecticForms V) where
  smul := nativeInversePullbackSymplecticForm
  one_smul B := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl
  mul_smul A D B := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl

def nativeRealSymplecticGroup (B : NativeSymplecticForms V) : Subgroup (V≃ₗ[ℝ]V) :=
  MulAction.stabilizer _ B

theorem nativeRealSymplecticGroup_mem_iff (B : NativeSymplecticForms V) (A : V≃ₗ[ℝ]V) :
    A∈nativeRealSymplecticGroup B ↔ ∀ x y : V, B.1 (A x) (A y)=B.1 x y := by
  change (A•B=B) ↔ _
  constructor
  · intro h x y
    have e := congrArg (fun D : NativeSymplecticForms V => D.1 (A x) (A y)) h
    change B.1 (A.symm (A x)) (A.symm (A y))=B.1 (A x) (A y) at e
    rw [A.symm_apply_apply,A.symm_apply_apply] at e
    exact e.symm
  · intro h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change B.1 (A.symm x) (A.symm y)=B.1 x y
    simpa only [A.apply_symm_apply] using (h (A.symm x) (A.symm y)).symm

variable [FiniteDimensional ℝ V]

theorem nativeRealGL_symplectic_action_transitive (B C : NativeSymplecticForms V) :
    ∃ A : V≃ₗ[ℝ]V, A•B=C := by
  obtain ⟨A,hA⟩ := nativeAlternatingForms_isometry_of_equal_rank B.1 C.1
    B.2.1 B.2.2 C.2.1 C.2.2 rfl
  refine ⟨A,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change B.1 (A.symm x) (A.symm y)=C.1 x y
  simpa only [A.apply_symm_apply] using (hA (A.symm x) (A.symm y)).symm

/-- The actual homogeneous quotient GL(V)/Sp(V,Ω), rather than just its orbit. -/
def nativeSymplecticFormsQuotient (B : NativeSymplecticForms V) :
    ((V≃ₗ[ℝ]V) ⧸ nativeRealSymplecticGroup B) ≃ NativeSymplecticForms V :=
  (MulAction.orbitEquivQuotientStabilizer (V≃ₗ[ℝ]V) B).symm.trans
    ⟨Subtype.val,fun C => ⟨C,nativeRealGL_symplectic_action_transitive B C⟩,
      (fun _ => rfl),(fun _ => rfl)⟩

theorem nativeSymplecticFormsQuotient_apply_mk
    (B : NativeSymplecticForms V) (A : V≃ₗ[ℝ]V) (x y : V) :
    (nativeSymplecticFormsQuotient B (QuotientGroup.mk A)).1 x y =
      B.1 (A.symm x) (A.symm y) := rfl

#print axioms nativeRealGL_symplectic_action_transitive
#print axioms nativeSymplecticFormsQuotient
end CannasHarness.Smooth.HW08ActualHomogeneous
