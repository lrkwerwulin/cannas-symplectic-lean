import CannasHarness.Chapter26ActualUNativeLieGroup
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The actual unitary Lie algebra is the true group tangent at I. The
derivative of the actual matrix inclusion, evaluated in the chosen
Gram chart, is the literal full skew inclusion. -/

namespace CannasHarness.Smooth.Ch26FullUnitary

open Set Function Filter Matrix IsManifold Ch26SpecialUnitary
open scoped Matrix.Norms.Operator ContDiff Manifold Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : Type*} [Fintype n]
local notation "Mat" => Matrix n n ℂ
local notation "K" => URealSkew n
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "IU" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,Mat)

theorem actualURealSkew_complete : CompleteSpace K := by
  apply IsComplete.completeSpace_coe
  have h : IsClosed {A : Mat | suHermitianNormalCLM A = 0} :=
    isClosed_eq suHermitianNormalCLM.continuous continuous_const
  have he : {A : Mat | suHermitianNormalCLM A = 0} = (uSkewModel n : Set Mat) :=
    Set.ext fun A => (uSkewModel_mem_iff_normal A).symm
  rw [← he]
  exact h.isComplete

variable [DecidableEq n]

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  actualU_native_lieGroup
local notation "𝔲" => GroupLieAlgebra IU G

def uNativeMatrixReadout (g : G) : Mat := g.val

def uNativeMatrixInUnitChart (X : K) : Mat := uNativeMatrixReadout ((extChartAt IU (1:G)).symm X)

theorem uUnitExtChart_at_one : extChartAt IU (1:G) (1:G) = 0 :=
  (uTranslatedNormalChart_center (1:G)).2

theorem uUnitMatrixReadout_eq_native_inverse :
    uNativeMatrixInUnitChart (n:=n) = fun X : K => (actualUIdentityNormalChart.symm X).val := by
  funext X
  change ((uTranslatedNormalChart (1:G)).symm X).val = _
  rw [uTranslatedNormalChart_symm_apply,one_mul]

theorem uReadout_unit_chart_smooth : ContDiffAt ℝ ∞ (uNativeMatrixInUnitChart (n:=n)) (0:K) := by
  rw [uUnitMatrixReadout_eq_native_inverse]
  exact actualUIdentityNormalChart_inverse_contDiffOn.contDiffAt
    (actualUIdentityNormalChart.open_target.mem_nhds actualUIdentityNormalChart_zero.1)

theorem uReadout_unit_chart_derivative :
    HasFDerivAt (uNativeMatrixInUnitChart (n:=n)) (uSkewModel n).subtypeL (0:K) := by
  rw [uUnitMatrixReadout_eq_native_inverse]
  exact actualUIdentityNormalChart_inverse_hasFDerivAt_zero

theorem uMatrixReadout_mfderiv_at_one :
    mfderiv IU IM (uNativeMatrixReadout (n:=n)) (1:G) = (uSkewModel n).subtypeL := by
  have hd : MDifferentiableAt IU IM (uNativeMatrixReadout (n:=n)) (1:G) :=
    (actualU_matrix_inclusion_smooth (1:G)).mdifferentiableAt (by simp)
  rw [hd.mfderiv,ModelWithCorners.range_eq_univ,fderivWithin_univ,uUnitExtChart_at_one]
  have he : writtenInExtChartAt IU IM (1:G) (uNativeMatrixReadout (n:=n)) =
      uNativeMatrixInUnitChart (n:=n) := by
    funext X
    simp [writtenInExtChartAt,uNativeMatrixInUnitChart]
  rw [he]
  exact uReadout_unit_chart_derivative.fderiv

def uAmbientLeftLinear (A : Mat) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.mul ℝ Mat A

def uAmbientRightLinear (A : Mat) : Mat →L[ℝ] Mat :=
  (ContinuousLinearMap.mul ℝ Mat).flip A

theorem uAmbientLeftLinear_mfderiv (A B : Mat) :
    mfderiv IM IM (uAmbientLeftLinear A) B = uAmbientLeftLinear A :=
  (uAmbientLeftLinear A).hasFDerivAt.hasMFDerivAt.mfderiv

theorem uMatrixReadout_pushes_leftInvariant (g : G) (v : 𝔲) :
    mfderiv IU IM (uNativeMatrixReadout (n:=n)) g (mulInvariantVectorField v g) =
      g.val * (show K from v).val := by
  let J := uNativeMatrixReadout (n:=n)
  let L : G → G := (g * ·)
  let ℒ : Mat →L[ℝ] Mat := uAmbientLeftLinear g.val
  have hJ (q : G) : MDifferentiableAt IU IM J q :=
    (actualU_matrix_inclusion_smooth q).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IU IU L (1:G) :=
    (contMDiff_mul_left (I := IU) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp)
  have hℒ : MDifferentiableAt IM IM ℒ (J (1:G)) :=
    ℒ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have heL : L (1:G) = g := mul_one g
  have he : J ∘ L = ℒ ∘ J := rfl
  calc
    _ = mfderiv IU IM (J ∘ L) (1:G) v :=
      (mfderiv_comp_apply_of_eq (1:G) (hJ g) hL heL v).symm
    _ = mfderiv IU IM (ℒ ∘ J) (1:G) v := by rw [he]
    _ = mfderiv IM IM ℒ (J (1:G)) (mfderiv IU IM J (1:G) v) :=
      mfderiv_comp_apply _ hℒ (hJ (1:G)) v
    _ = _ := by
      rw [show mfderiv IM IM ℒ (J (1:G)) = ℒ from uAmbientLeftLinear_mfderiv _ _,
        show mfderiv IU IM J (1:G) = _ from uMatrixReadout_mfderiv_at_one]
      rfl

#print axioms actualURealSkew_complete
#print axioms uReadout_unit_chart_derivative
#print axioms uMatrixReadout_mfderiv_at_one
#print axioms uMatrixReadout_pushes_leftInvariant

end
end CannasHarness.Smooth.Ch26FullUnitary
