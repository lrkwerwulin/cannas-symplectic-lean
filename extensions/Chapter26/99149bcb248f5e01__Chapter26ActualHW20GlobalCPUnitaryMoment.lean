import CannasHarness.Chapter26ActualHW20GlobalCPMatrixLift
import CannasHarness.Chapter26ActualHW20GlobalCPMomentDescent
import CannasHarness.Chapter25ActualHW19UnitaryMoment

/-! The genuine U(n+1) action on all of the original projectivization, and
its equivariant Hamiltonian map for the genuine descended Fubini--Study
form. With the positive trace pairing the matrix coefficient is negative;
the scalar hint's i/2 coefficient has the positive sign. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch25HW19Unitary Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP
open scoped CannasHarness.Smooth.Ch25HW19Unitary

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "M" => Matrix N N ℂ
local notation "U" => Matrix.unitaryGroup N ℂ
local notation "K" => UnitaryModel N
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,K →L[ℝ] ℝ)

local instance : NormedAddCommGroup K := (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K := inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))

variable (n) in
def hw20UnitaryLinearLift : HW20ComplexLinearLift n K U :=
  hw20ComplexLinearLiftFromRaw (n := n) (actualUnitaryNatural (ι := N))
    (fun g => hw20ComplexMatrixLinear (g:M)) (fun g z => hw20ComplexMatrixLinear_raw (g:M) z)

theorem hw20UnitaryLinearLift_inner (g : U) (u v : E) :
    inner ℂ ((hw20UnitaryLinearLift n).linear g u) ((hw20UnitaryLinearLift n).linear g v) =
      inner ℂ u v := by
  change inner ℂ (hw20ComplexMatrixLinear (g:M) u) (hw20ComplexMatrixLinear (g:M) v) = _
  simp only [hw20EuclideanInner_raw, hw20ComplexMatrixLinear_raw, vectorHerm_unitary_invariant]

theorem hw20UnitaryLinearLift_squareNorm (g : U) (z : E) :
    bookSquareNorm ((hw20UnitaryLinearLift n).linear g z) = bookSquareNorm z := by
  simp only [bookSquareNorm,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),hw20UnitaryLinearLift_inner]

theorem hw20UnitaryLinearLift_fundamental (X : K) (z : E) :
    (hw20UnitaryLinearLift n).homogeneousAction.fundamental X z = ambientUnitaryGenerator X z := by
  calc
    _ = (hw20CPRawEquiv n).symm ((actualUnitaryNatural (ι := N)).fundamental X (hw20CPRawEquiv n z)) :=
      hw20ComplexLinearLiftFromRaw_fundamental (actualUnitaryNatural (ι := N))
        (fun g : U => hw20ComplexMatrixLinear (g:M))
        (fun g w => hw20ComplexMatrixLinear_raw (g:M) w) X z
    _ = _ := by
      rw [actualUnitaryNatural_fundamental]
      apply (hw20CPRawEquiv n).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (hw20ComplexMatrixLinear_raw (X:M) z).symm

variable (n) in
def hw20OriginalCPUnitaryAction : SmoothAction K U F P :=
  (hw20UnitaryLinearLift n).projectiveAction

theorem hw20OriginalCPUnitaryAction_on_ray (g : U) (z : E) (hz : z ≠ 0) :
    (hw20OriginalCPUnitaryAction n).action g (hw20CPProjection n z) =
      hw20CPProjection n (hw20ComplexMatrixLinear (g:M) z) :=
  (hw20UnitaryLinearLift n).projectiveMap_projection g z hz

def hw20UnitaryMomentHom (z : E) : K →L[ℝ] ℝ :=
  (bookSquareNorm z)⁻¹ • rankMomentCovector (-(1/2 : ℝ)) (hw20CPRawEquiv n z)

theorem hw20UnitaryMomentHom_apply (z : E) (X : K) :
    hw20UnitaryMomentHom z X = rayHamiltonian (ambientUnitaryGenerator X) z := by
  rw [hw20UnitaryMomentHom,_root_.smul_apply,smul_eq_mul]
  change (bookSquareNorm z)⁻¹ * traceDual
    (matrixRankMoment (-(1/2 : ℝ)) (hw20CPRawEquiv n z)) X = _
  rw [traceDual_rankMoment_apply,rayHamiltonian,hw20EuclideanInner_raw,
    show ambientUnitaryGenerator X z = hw20ComplexMatrixLinear (X:M) z from rfl,
    hw20ComplexMatrixLinear_raw]
  simp only [div_eq_mul_inv]
  ring

theorem hw20UnitaryMomentHom_scale (a : ℂ) (z : E) (ha : a ≠ 0) (hz : z ≠ 0) :
    hw20UnitaryMomentHom (a • z) = hw20UnitaryMomentHom z := by
  ext X
  simp only [hw20UnitaryMomentHom_apply,rayHamiltonian_const_scale _ _ _ ha hz]

theorem hw20UnitaryMomentHom_smooth (z : E) (hz : z ≠ 0) :
    ContMDiffAt IE ID ∞ hw20UnitaryMomentHom z := by
  have hp := (hw20BookSquareNorm_contDiff (n := n)).contDiffAt.inv (bookSquareNorm_ne hz)
  have hE : ContMDiff IE 𝓘(ℝ,(N → ℂ)) ∞ (hw20CPRawEquiv n) :=
    ((hw20CPRawEquiv n).toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff
  have hA := (rankMomentCovector_smooth (ι := N) (-(1/2 : ℝ))).comp hE
  exact hp.contMDiffAt.smul hA.contMDiffAt

theorem hw20UnitaryMomentHom_equivariant (g : U) (z : E) (X : K) :
    hw20UnitaryMomentHom ((hw20UnitaryLinearLift n).linear g z) X =
      hw20UnitaryMomentHom z (adjointAtOne (D := K) g⁻¹ X) := by
  simp only [hw20UnitaryMomentHom,hw20UnitaryLinearLift_squareNorm,_root_.smul_apply,smul_eq_mul]
  change (bookSquareNorm z)⁻¹ * rankMomentCovector (-(1/2 : ℝ))
    (hw20CPRawEquiv n (hw20ComplexMatrixLinear (g:M) z)) X = _
  rw [hw20ComplexMatrixLinear_raw,← actualUnitaryNatural_action]
  exact congrArg ((bookSquareNorm z)⁻¹ * ·) (nativeRankMoment_equivariant (-(1/2 : ℝ)) g _ X)

variable (n) in
def hw20OriginalCPUnitaryMoment (p : P) : K →L[ℝ] ℝ :=
  hw20CPDescendedMoment hw20UnitaryMomentHom p

variable (n) in
theorem hw20OriginalCPUnitaryMoment_isMomentMap :
    IsMomentMap (hw20OriginalCPUnitaryAction n) (hw20OriginalFubiniStudy n)
      (hw20OriginalCPUnitaryMoment n) := by
  apply (hw20UnitaryLinearLift n).projectiveAction_moment hw20UnitaryMomentHom
    hw20UnitaryMomentHom_scale hw20UnitaryMomentHom_smooth
    (fun g z X _ => hw20UnitaryMomentHom_equivariant g z X)
  intro X z u hz
  simp only [hw20UnitaryMomentHom_apply,hw20UnitaryLinearLift_fundamental]
  exact rayHamiltonian_homogeneous_FS _ z u hz (ambientUnitaryGenerator_skew X)

variable (n) in
theorem hw20OriginalCPUnitary_isHamiltonian :
    (hw20OriginalCPUnitaryAction n).IsHamiltonian (hw20OriginalFubiniStudy n) :=
  ⟨(hw20UnitaryLinearLift n).projectiveAction_preservesFS hw20UnitaryLinearLift_inner,
    hw20OriginalCPUnitaryMoment n, hw20OriginalCPUnitaryMoment_isMomentMap n⟩

theorem hw20OriginalCPUnitaryMoment_on_ray (z : E) (hz : z ≠ 0) :
    hw20OriginalCPUnitaryMoment n (hw20CPProjection n z) = hw20UnitaryMomentHom z :=
  hw20CPDescendedMoment_projection _ hw20UnitaryMomentHom_scale z hz

/-- The literal scalar hint divided by the homogeneous squared norm. -/
theorem hw20OriginalCPUnitaryMoment_scalar_formula (z : E) (hz : z ≠ 0) (X : K) :
    hw20OriginalCPUnitaryMoment n (hw20CPProjection n z) X =
      ((Complex.I / 2) * vectorHerm (hw20CPRawEquiv n z) ((X:M) *ᵥ hw20CPRawEquiv n z)).re /
        bookSquareNorm z := by
  rw [hw20OriginalCPUnitaryMoment_on_ray z hz, hw20UnitaryMomentHom, _root_.smul_apply, smul_eq_mul]
  change (bookSquareNorm z)⁻¹ * traceDual
    (matrixRankMoment (-(1/2 : ℝ)) (hw20CPRawEquiv n z)) X = _
  rw [traceDual_apply,tracePositive,printedHint_is_corrected_trace]
  simp only [div_eq_mul_inv]
  ring

variable (n) in
def hw20OriginalCPUnitaryMomentMatrix (p : P) : K :=
  (traceDualEquiv (ι := N)).symm (hw20OriginalCPUnitaryMoment n p)

theorem hw20OriginalCPUnitaryMomentMatrix_trace (p : P) (X : K) :
    tracePositive (hw20OriginalCPUnitaryMomentMatrix n p : M) (X:M) =
      hw20OriginalCPUnitaryMoment n p X := by
  change (traceDualEquiv (ι := N)) ((traceDualEquiv (ι := N)).symm
    (hw20OriginalCPUnitaryMoment n p)) X = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Under the positive trace identification, the original answer is the
negative i/2 rank-one projector, for every nonzero representative. -/
theorem hw20OriginalCPUnitaryMomentMatrix_formula (z : E) (hz : z ≠ 0) :
    (hw20OriginalCPUnitaryMomentMatrix n (hw20CPProjection n z) : M) =
      (-(Complex.I / 2) / (bookSquareNorm z : ℂ)) •
        Matrix.vecMulVec (hw20CPRawEquiv n z) (star (hw20CPRawEquiv n z)) := by
  have he : hw20OriginalCPUnitaryMomentMatrix n (hw20CPProjection n z) =
      (bookSquareNorm z)⁻¹ • matrixRankMoment (-(1/2 : ℝ)) (hw20CPRawEquiv n z) := by
    apply (traceDualEquiv (ι := N)).injective
    rw [hw20OriginalCPUnitaryMomentMatrix, ContinuousLinearEquiv.apply_symm_apply,
      hw20OriginalCPUnitaryMoment_on_ray z hz,hw20UnitaryMomentHom,map_smul]
    rfl
  rw [he]
  change (bookSquareNorm z)⁻¹ • (matrixRankMoment (-(1/2 : ℝ)) (hw20CPRawEquiv n z) : M) = _
  rw [correctedRankMoment_literal, ← Complex.coe_smul, smul_smul]
  congr 1
  simp only [Complex.ofReal_inv,div_eq_mul_inv]
  ring

#print axioms hw20UnitaryLinearLift
#print axioms hw20UnitaryLinearLift_fundamental
#print axioms hw20OriginalCPUnitaryAction_on_ray
#print axioms hw20OriginalCPUnitaryMoment_isMomentMap
#print axioms hw20OriginalCPUnitary_isHamiltonian
#print axioms hw20OriginalCPUnitaryMoment_scalar_formula
#print axioms hw20OriginalCPUnitaryMomentMatrix_trace
#print axioms hw20OriginalCPUnitaryMomentMatrix_formula
end CannasHarness.Smooth.Ch26HW20NativeCP
