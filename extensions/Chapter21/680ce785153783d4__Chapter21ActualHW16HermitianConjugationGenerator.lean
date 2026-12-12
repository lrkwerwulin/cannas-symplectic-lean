import CannasHarness.Chapter21ActualHW16UnitaryConjugationFlow
import CannasHarness.Chapter21ActualHW16HermitianKernel
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The actual unitary group action and its generated field on the real
Hermitian matrix space itself, not just an ambient derivative formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar

omit [Fintype ι] [DecidableEq ι] in
theorem hw16SelfAdjoint_matrix_eq (ξ : H) : (ξ : M)ᴴ = (ξ : M) :=
  (Matrix.star_eq_conjTranspose (ξ : M)).symm.trans (selfAdjoint.mem_iff.mp ξ.property)

@[implicit_reducible]
def hw16HermitianUnitaryAction : MulAction U H where
  smul A ξ := ⟨hw16UnitaryConjugate A ξ, selfAdjoint.mem_iff.mpr
    ((Matrix.star_eq_conjTranspose _).trans (hw16UnitaryConjugate_hermitian A (hw16SelfAdjoint_matrix_eq ξ)))⟩
  one_smul ξ := by
    apply Subtype.ext
    change (1:M) * (ξ:M) * (1:M)ᴴ = _
    simp only [Matrix.conjTranspose_one,one_mul,mul_one]
  mul_smul A B ξ := by
    apply Subtype.ext
    change ((A:M)*(B:M)) * (ξ:M) * ((A:M)*(B:M))ᴴ =
      (A:M) * ((B:M)*(ξ:M)*(B:M)ᴴ) * (A:M)ᴴ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

def hw16ActualHermitianOrbit (X : M) (hX : Xᴴ = -X) (ξ : H) (t : ℝ) : H :=
  (hw16HermitianUnitaryAction (ι := ι)).smul (hw16UnitaryExpCurve X hX t) ξ

theorem hw16ActualHermitianOrbit_coe (X : M) (hX : Xᴴ = -X) (ξ : H) (t : ℝ) :
    (hw16ActualHermitianOrbit X hX ξ t : M) = hw16ExponentialConjugation X hX ξ t := rfl

theorem hw16ActualHermitianOrbit_zero (X : M) (hX : Xᴴ = -X) (ξ : H) :
    hw16ActualHermitianOrbit X hX ξ 0 = ξ :=
  Subtype.ext (hw16ExponentialConjugation_zero X hX ξ)

theorem hw16ActualHermitianOrbit_add (X : M) (hX : Xᴴ = -X) (ξ : H) (s t : ℝ) :
    hw16ActualHermitianOrbit X hX ξ (s+t) =
      hw16ActualHermitianOrbit X hX (hw16ActualHermitianOrbit X hX ξ t) s := by
  unfold hw16ActualHermitianOrbit
  rw [hw16UnitaryExpCurve_add]
  exact (hw16HermitianUnitaryAction (ι := ι)).mul_smul _ _ _

def hw16HermitianGenerator (X : M) (hX : Xᴴ = -X) (ξ : H) : H :=
  ⟨X*(ξ:M)-(ξ:M)*X, selfAdjoint.mem_iff.mpr
    ((Matrix.star_eq_conjTranspose _).trans (hw16AdjointRight_hermitian (hw16SelfAdjoint_matrix_eq ξ) hX))⟩

omit [DecidableEq ι] in
theorem hw16HermitianGenerator_coe (X : M) (hX : Xᴴ = -X) (ξ : H) :
    (hw16HermitianGenerator X hX ξ : M) = X*(ξ:M)-(ξ:M)*X := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem hw16SelfAdjointPartL_of_mem {A : M} (hA : A ∈ selfAdjoint M) :
    selfAdjointPartL ℝ M A = ⟨A,hA⟩ := by
  apply Subtype.ext
  have h : IsSelfAdjoint A := selfAdjoint.mem_iff.mp hA
  exact h.coe_selfAdjointPart_apply ℝ

theorem hw16HermitianGenerator_smooth (X : M) (hX : Xᴴ = -X) :
    ContDiff ℝ ∞ (hw16HermitianGenerator X hX) := by
  let P : M →L[ℝ] H := selfAdjointPartL ℝ M
  have hIncl : ContDiff ℝ ∞ (fun ξ : H => (ξ : M)) :=
    (selfAdjoint.submodule ℝ M).subtypeL.contDiff
  have hA : ContDiff ℝ ∞ (fun ξ : H => X*(ξ:M)-(ξ:M)*X) :=
    (contDiff_const.mul hIncl).sub (hIncl.mul contDiff_const)
  have he : P ∘ (fun ξ : H => X*(ξ:M)-(ξ:M)*X) = hw16HermitianGenerator X hX := by
    funext ξ
    exact hw16SelfAdjointPartL_of_mem (hw16HermitianGenerator X hX ξ).property
  rw [← he]
  exact P.contDiff.comp hA

theorem hw16ActualHermitianOrbit_hasDerivAt (X : M) (hX : Xᴴ = -X) (ξ : H) (t : ℝ) :
    HasDerivAt (hw16ActualHermitianOrbit X hX ξ)
      (hw16HermitianGenerator X hX (hw16ActualHermitianOrbit X hX ξ t)) t := by
  let P : M →L[ℝ] H := selfAdjointPartL ℝ M
  have h := P.hasFDerivAt.comp_hasDerivAt t (hw16ExponentialConjugation_hasDerivAt X hX ξ t)
  have he : P ∘ hw16ExponentialConjugation X hX ξ = hw16ActualHermitianOrbit X hX ξ := by
    funext s
    exact hw16SelfAdjointPartL_of_mem (hw16ActualHermitianOrbit X hX ξ s).property
  have hv : P (X*hw16ExponentialConjugation X hX ξ t - hw16ExponentialConjugation X hX ξ t*X) =
      hw16HermitianGenerator X hX (hw16ActualHermitianOrbit X hX ξ t) :=
    hw16SelfAdjointPartL_of_mem (hw16HermitianGenerator X hX (hw16ActualHermitianOrbit X hX ξ t)).property
  rw [he,hv] at h
  exact h

/-- The infinitesimal vector field for the actual U(n)-action on H is the
literal matrix commutator. -/
theorem homework16_5_actual_Hermitian_conjugation_generator (X : M) (hX : Xᴴ = -X) (ξ : H) :
    HasDerivAt (hw16ActualHermitianOrbit X hX ξ) (hw16HermitianGenerator X hX ξ) 0 := by
  simpa only [hw16ActualHermitianOrbit_zero] using hw16ActualHermitianOrbit_hasDerivAt X hX ξ 0

#print axioms hw16HermitianUnitaryAction
#print axioms hw16HermitianGenerator_smooth
#print axioms hw16ActualHermitianOrbit_add
#print axioms hw16ActualHermitianOrbit_hasDerivAt
#print axioms homework16_5_actual_Hermitian_conjugation_generator
end CannasHarness.Smooth.Ch21HW16
