import CannasHarness.Chapter26ActualSUNativeLieGroup
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Actual intrinsic SU tangents and the genuine derivative of matrix
inclusion. The corrected normal chart has identity ambient differential
at I, so the derivative is the original traceless skew inclusion with no
Cayley scaling. The same derivative pushes the true invariant fields. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Set Function Filter Matrix IsManifold
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n]
local notation "Mat" => Matrix n n ℂ
local notation "S" => ActualSU n
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "IS" => 𝓘(ℝ,S)
local notation "IM" => 𝓘(ℝ,Mat)

theorem actualSUSkewTraceModel_complete : CompleteSpace S := by
  apply IsComplete.completeSpace_coe
  have h₁ : IsClosed {A : Mat | Aᴴ = -A} :=
    isClosed_eq (suRealAdjointCLM (n:=n)).continuous continuous_neg
  have h₂ : IsClosed {A : Mat | A.trace = 0} := by
    simpa only [complexMatrixTraceCLM_apply] using
      (isClosed_eq (complexMatrixTraceCLM (n:=n)).continuous continuous_const :
        IsClosed {A : Mat | complexMatrixTraceCLM A = 0})
  exact (h₁.inter h₂).isComplete

variable [DecidableEq n] [Nonempty n]

def suActualNormalIndex (n : Type*) [Nonempty n] : n := Classical.choice inferInstance

@[implicit_reducible]
def actualSUChosenNormalAtlas (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    ChartedSpace (ActualSU n) (Matrix.specialUnitaryGroup n ℂ) :=
  actualSUTranslatedNormalAtlas (suActualNormalIndex n)

attribute [local instance] actualSUChosenNormalAtlas

theorem actualSUChosenNormalManifold : IsManifold IS ∞ G :=
  actualSUTranslatedNormalManifold (suActualNormalIndex n)

theorem actualSUChosenNativeLieGroup : LieGroup IS ∞ G :=
  actualSU_native_lieGroup (suActualNormalIndex n)

attribute [local instance] actualSUChosenNormalManifold actualSUChosenNativeLieGroup
local notation "𝔰" => GroupLieAlgebra IS G

def suNativeMatrixReadout (g : G) : Mat := g.val

def suNativeMatrixInUnitChart (X : S) : Mat :=
  suNativeMatrixReadout ((extChartAt IS (1:G)).symm X)

theorem suUnitExtChart_at_one : extChartAt IS (1:G) (1:G) = 0 :=
  (suTranslatedNormalChart_center (suActualNormalIndex n) (1:G)).2

theorem suUnitMatrixReadout_eq_native_inverse :
    suNativeMatrixInUnitChart (n := n) =
      (fun X : S => ((actualSUIdentityNormalChart (suActualNormalIndex n)).symm X).val) := by
  funext X
  change ((suTranslatedNormalChart (suActualNormalIndex n) (1:G)).symm X).val = _
  rw [suTranslatedNormalChart_symm_apply, one_mul]

theorem suReadout_unit_chart_smooth :
    ContDiffAt ℝ ∞ (suNativeMatrixInUnitChart (n := n)) (0:S) := by
  rw [suUnitMatrixReadout_eq_native_inverse]
  let j := suActualNormalIndex n
  exact (actualSUIdentityNormalChart_inverse_contDiffOn j).contDiffAt
    ((actualSUIdentityNormalChart j).open_target.mem_nhds (actualSUIdentityNormalChart_zero j).1)

theorem suReadout_unit_chart_derivative :
    HasFDerivAt (suNativeMatrixInUnitChart (n := n)) (suSubmodule n).subtypeL (0:S) := by
  rw [suUnitMatrixReadout_eq_native_inverse]
  exact actualSUIdentityNormalChart_inverse_hasFDerivAt_zero (suActualNormalIndex n)

theorem suMatrixReadout_mfderiv_at_one :
    mfderiv IS IM (suNativeMatrixReadout (n := n)) (1:G) = (suSubmodule n).subtypeL := by
  have hd : MDifferentiableAt IS IM (suNativeMatrixReadout (n := n)) (1:G) :=
    (actualSU_matrix_inclusion_smooth (suActualNormalIndex n) (1:G)).mdifferentiableAt (by simp)
  rw [hd.mfderiv,ModelWithCorners.range_eq_univ,fderivWithin_univ,suUnitExtChart_at_one]
  have he : writtenInExtChartAt IS IM (1:G) (suNativeMatrixReadout (n := n)) =
      suNativeMatrixInUnitChart (n := n) := by
    funext X
    simp [writtenInExtChartAt,suNativeMatrixInUnitChart]
  rw [he]
  exact suReadout_unit_chart_derivative.fderiv

def suAmbientLeftLinear (A : Mat) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.mul ℝ Mat A

def suAmbientRightLinear (A : Mat) : Mat →L[ℝ] Mat :=
  (ContinuousLinearMap.mul ℝ Mat).flip A

omit [Nonempty n] in
theorem suAmbientLeftLinear_mfderiv (A B : Mat) :
    mfderiv IM IM (suAmbientLeftLinear A) B = suAmbientLeftLinear A :=
  (suAmbientLeftLinear A).hasFDerivAt.hasMFDerivAt.mfderiv

theorem suMatrixReadout_pushes_leftInvariant (g : G) (v : 𝔰) :
    mfderiv IS IM (suNativeMatrixReadout (n := n)) g (mulInvariantVectorField v g) =
      g.val * (show S from v).val := by
  let J := suNativeMatrixReadout (n := n)
  let L : G → G := (g * ·)
  let ℒ : Mat →L[ℝ] Mat := suAmbientLeftLinear g.val
  have hJ (q : G) : MDifferentiableAt IS IM J q :=
    (actualSU_matrix_inclusion_smooth (suActualNormalIndex n) q).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IS IS L (1:G) :=
    (contMDiff_mul_left (I := IS) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp)
  have hℒ : MDifferentiableAt IM IM ℒ (J (1:G)) :=
    ℒ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have heL : L (1:G) = g := mul_one g
  have he : J ∘ L = ℒ ∘ J := rfl
  calc
    _ = mfderiv IS IM (J ∘ L) (1:G) v :=
      (mfderiv_comp_apply_of_eq (1:G) (hJ g) hL heL v).symm
    _ = mfderiv IS IM (ℒ ∘ J) (1:G) v := by rw [he]
    _ = mfderiv IM IM ℒ (J (1:G)) (mfderiv IS IM J (1:G) v) :=
      mfderiv_comp_apply _ hℒ (hJ (1:G)) v
    _ = _ := by
      rw [show mfderiv IM IM ℒ (J (1:G)) = ℒ from suAmbientLeftLinear_mfderiv _ _,
        show mfderiv IS IM J (1:G) = _ from suMatrixReadout_mfderiv_at_one]
      rfl

#print axioms actualSUSkewTraceModel_complete
#print axioms suReadout_unit_chart_derivative
#print axioms suMatrixReadout_mfderiv_at_one
#print axioms suMatrixReadout_pushes_leftInvariant

end
end CannasHarness.Smooth.Ch26SpecialUnitary
