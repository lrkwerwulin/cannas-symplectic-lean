import CannasHarness.Chapter21ActualHW16HermitianDiagonalization
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Multiplicities are intrinsic dimensions of the actual complex eigen-equation.
The diagonal eigenspace is linearly equivalent to the functions on the exact
eigenvalue fibre, including the empty fibre. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "V" => ι → ℂ
attribute [local instance] hw16HermitianUnitaryAction

omit [DecidableEq ι] in
def hw16ActualEigenspace (T : M) (z : ℂ) : Submodule ℂ V :=
  LinearMap.ker (T.mulVecLin - z • (LinearMap.id : V →ₗ[ℂ] V))

omit [DecidableEq ι] in
theorem hw16ActualEigenspace_mem_iff (T : M) (z : ℂ) (x : V) :
    x ∈ hw16ActualEigenspace T z ↔ T *ᵥ x = z • x := by
  simp only [hw16ActualEigenspace,LinearMap.mem_ker,LinearMap.sub_apply,
    Matrix.mulVecLin_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]

theorem hw16UnitaryConjugate_mulVec (A : U) (T : M) (x : V) :
    hw16UnitaryConjugate A T *ᵥ ((A:M) *ᵥ x) = (A:M) *ᵥ (T *ᵥ x) := by
  have h : (A:M)ᴴ * (A:M) = 1 := (Unitary.mem_iff.mp A.property).1
  change ((A:M)*T*(A:M)ᴴ) *ᵥ ((A:M) *ᵥ x) = _
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc ((A:M)*T),h,mul_one,← Matrix.mulVec_mulVec]

/-- Multiplication by the literal unitary matrix transports the eigen-equation. -/
def hw16UnitaryEigenspaceTransport (A : U) (ξ : H) (z : ℂ) :
    hw16ActualEigenspace (ξ:M) z →ₗ[ℂ] hw16ActualEigenspace ((A • ξ : H) : M) z :=
  LinearMap.codRestrict _ ((A:M).mulVecLin.comp (hw16ActualEigenspace (ξ:M) z).subtype) fun x => by
    apply (hw16ActualEigenspace_mem_iff _ _ _).mpr
    change hw16UnitaryConjugate A (ξ:M) *ᵥ ((A:M) *ᵥ (x:V)) = z • ((A:M) *ᵥ (x:V))
    rw [hw16UnitaryConjugate_mulVec,(hw16ActualEigenspace_mem_iff _ _ _).mp x.property,
      Matrix.mulVec_smul]

theorem hw16UnitaryEigenspaceTransport_injective (A : U) (ξ : H) (z : ℂ) :
    Function.Injective (hw16UnitaryEigenspaceTransport A ξ z) := by
  intro a b hab
  have he : (A:M) *ᵥ (a:V) = (A:M) *ᵥ (b:V) :=
    congrArg (fun x : hw16ActualEigenspace ((A • ξ : H) : M) z => (x:V)) hab
  have h : (A:M)ᴴ * (A:M) = 1 := (Unitary.mem_iff.mp A.property).1
  apply Subtype.ext
  simpa only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec] using
    congrArg (fun x : V => (A:M)ᴴ *ᵥ x) he

omit [DecidableEq ι] in
def hw16ActualEigenMultiplicity (T : M) (z : ℂ) : ℕ :=
  Module.finrank ℂ (hw16ActualEigenspace T z)

theorem hw16ActualEigenMultiplicity_smul (A : U) (ξ : H) (z : ℂ) :
    hw16ActualEigenMultiplicity ((A • ξ : H) : M) z = hw16ActualEigenMultiplicity (ξ:M) z := by
  have hle (B : U) (η : H) : hw16ActualEigenMultiplicity (η:M) z ≤
      hw16ActualEigenMultiplicity ((B • η : H) : M) z :=
    LinearMap.finrank_le_finrank_of_injective (hw16UnitaryEigenspaceTransport_injective B η z)
  exact le_antisymm (by simpa only [inv_smul_smul] using hle A⁻¹ (A • ξ)) (hle A ξ)

theorem hw16RealDiagonal_eigenspace_iff (ls : ι → ℝ) (z : ℂ) (x : V) :
    x ∈ hw16ActualEigenspace (hw16RealDiagonal ls : M) z ↔
      ∀ i, (ls i : ℂ) ≠ z → x i = 0 := by
  rw [hw16ActualEigenspace_mem_iff]
  constructor
  · intro h i hi
    have he := congrFun h i
    change (Matrix.diagonal (fun k => (ls k : ℂ)) *ᵥ x) i = z * x i at he
    rw [Matrix.mulVec_diagonal] at he
    by_contra hn
    exact hi (mul_right_cancel₀ hn he)
  · intro h
    funext i
    change (Matrix.diagonal (fun k => (ls k : ℂ)) *ᵥ x) i = z * x i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : (ls i : ℂ) = z
    · rw [hi]
    · rw [h i hi,mul_zero,mul_zero]

/-- The actual diagonal eigenspace with multiplicity, not the mere set of eigenvalues. -/
def hw16RealDiagonal_eigenspaceEquiv (ls : ι → ℝ) (z : ℂ) :
    hw16ActualEigenspace (hw16RealDiagonal ls : M) z ≃ₗ[ℂ]
      ({i : ι // (ls i : ℂ) = z} → ℂ) := by
  classical
  refine
    { toFun := fun x i => (x:V) i
      invFun := fun y => ⟨fun i => if h : (ls i : ℂ) = z then y ⟨i,h⟩ else 0,?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  · apply (hw16RealDiagonal_eigenspace_iff ls z _).mpr
    intro i hi
    simp [hi]
  · intro x
    apply Subtype.ext
    funext i
    by_cases hi : (ls i : ℂ) = z
    · simp [hi]
    · simp [hi,(hw16RealDiagonal_eigenspace_iff ls z _).mp x.property i hi]
  · intro y
    funext i
    simp [i.property]

theorem hw16ActualEigenMultiplicity_realDiagonal (ls : ι → ℝ) (z : ℂ) :
    hw16ActualEigenMultiplicity (hw16RealDiagonal ls : M) z =
      Nat.card {i : ι // (ls i : ℂ) = z} := by
  classical
  unfold hw16ActualEigenMultiplicity
  rw [(hw16RealDiagonal_eigenspaceEquiv ls z).finrank_eq,
    Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]

#print axioms hw16ActualEigenspace_mem_iff
#print axioms hw16UnitaryEigenspaceTransport
#print axioms hw16ActualEigenMultiplicity_smul
#print axioms hw16RealDiagonal_eigenspaceEquiv
#print axioms hw16ActualEigenMultiplicity_realDiagonal
end CannasHarness.Smooth.Ch21HW16
