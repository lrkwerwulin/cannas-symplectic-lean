import CannasHarness.Chapter21ActualHW16CentralizerNativeLieAlgebra
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
open CannasHarness.Smooth.Ch21HW16
  CannasHarness.Smooth.Ch21HW16.NativeStabilizer CannasHarness.Smooth.Ch26FullUnitary
namespace IndependentHW16NativeStabilizer

attribute [local instance] actualStabilizerAtlas actualStabilizerManifold
  actualHermitianStabilizer_native_lieGroup actualUTranslatedNormalAtlas
  actualUTranslatedNormalManifold actualU_native_lieGroup actualURealSkew_complete

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev U := Matrix.unitaryGroup (Fin 2) ℂ
def eigenvalues (i : Fin 2) : ℂ := if i = 0 then 0 else 1
def ξ : selfAdjoint Mat :=
  ⟨Matrix.diagonal eigenvalues,by
    change star (Matrix.diagonal eigenvalues : Mat) = Matrix.diagonal eigenvalues
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply,eigenvalues]⟩
abbrev S := (hw16HermitianStabilizer ξ : Type)
abbrev K := (hw16HermitianStabilizerTangent ξ : Type)
abbrev I := 𝓘(ℝ,K)
abbrev IU := 𝓘(ℝ,URealSkew (Fin 2))
abbrev IM := 𝓘(ℝ,Mat)
abbrev T := GroupLieAlgebra I S
local instance : CompleteSpace K := FiniteDimensional.complete ℝ K
local instance : LieGroup I (minSmoothness ℝ 3) S := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
local instance : LieGroup IU (minSmoothness ℝ 3) U := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem raw_literal_subgroup_object :
    LieGroup I ∞ S ∧
    ContMDiff I IU ∞ (fun A : S => A.val) ∧
    (mfderiv I IM (fun A : S => A.val.val) 1).toLinearMap.range =
      hw16HermitianStabilizerTangent ξ :=
  ⟨actualHermitianStabilizer_native_lieGroup ξ,actualStabilizerInclusion_smooth ξ,
    actualStabilizerMatrix_mfderiv_range ξ⟩

theorem raw_literal_derivative_is_used (u : T) :
    (show URealSkew (Fin 2) from actualStabilizerNativeLieAlgebraHom ξ u).val =
      (mfderiv I IU (fun A : S => A.val) 1 u).val ∧
    (mfderiv I IM (fun A : S => A.val.val) 1 u) = (2:ℝ) • (show K from u).val := by
  refine ⟨rfl,?_⟩
  change mfderiv I IM (stabilizerMatrix : S → Mat) 1 u = _
  rw [actualStabilizerMatrix_mfderiv_at_one ξ]
  rfl

def centralPhase : Mat := Matrix.diagonal (fun _ : Fin 2 => Complex.I)

theorem raw_nonzero_phase_is_native_actual :
    centralPhase ≠ 0 ∧
      ∃ u : T, (show URealSkew (Fin 2) from actualStabilizerNativeLieAlgebraHom ξ u).val =
        centralPhase := by
  constructor
  · intro h0
    have h := congrArg (fun A : Mat => A 0 0) h0
    simp [centralPhase] at h
  · apply (homework16_3_native_stabilizer_lie_algebra ξ centralPhase).2
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [centralPhase,Matrix.conjTranspose_apply]
    · change centralPhase * Matrix.diagonal eigenvalues = Matrix.diagonal eigenvalues * centralPhase
      simp only [centralPhase,Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      exact mul_comm _ _

def offDiagonal : Mat := Matrix.single 0 1 1 - Matrix.single 1 0 1

theorem raw_skew_off_diagonal_cannot_lift :
    offDiagonalᴴ = -offDiagonal ∧
    ¬ ∃ u : T, (show URealSkew (Fin 2) from actualStabilizerNativeLieAlgebraHom ξ u).val =
      offDiagonal := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [offDiagonal,Matrix.conjTranspose_apply]
  · intro h
    have hc := ((homework16_3_native_stabilizer_lie_algebra ξ offDiagonal).1 h).2
    change offDiagonal * Matrix.diagonal eigenvalues = Matrix.diagonal eigenvalues * offDiagonal at hc
    have he := congrArg (fun A : Mat => A 0 1) hc
    norm_num [Matrix.mul_diagonal,Matrix.diagonal_mul,offDiagonal,eigenvalues] at he

#print axioms raw_literal_subgroup_object
#print axioms raw_literal_derivative_is_used
#print axioms raw_nonzero_phase_is_native_actual
#print axioms raw_skew_off_diagonal_cannot_lift

end IndependentHW16NativeStabilizer
