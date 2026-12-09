import CannasHarness.CodexAIGCUnnumbered27CP1MomentImage
import CannasHarness.CodexAIGCUnnumbered16CP1AffineArea

/-! §27.3, physical p.180 b003: the Hamiltonian differential on the
actual opposite normalized affine chart. The angular generator has speed one. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27CP1Moment

open Ch15ProjectiveCharts Ch16CP1AffineArea Ch16ProjectiveFSDescent
local notation "X" => Ch15Chart 1

private def oppReLinear : X →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : X →L[ℂ] ℂ).restrictScalars ℝ)

private def oppImLinear : X →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : X →L[ℂ] ℂ).restrictScalars ℝ)

private def oppRadiusSq (z : X) : ℝ := (oppReLinear z)^2 + (oppImLinear z)^2

private theorem oppRadiusSq_deriv (z : X) :
    HasFDerivAt oppRadiusSq
      ((2 * oppReLinear z) • oppReLinear + (2 * oppImLinear z) • oppImLinear) z := by
  have h := ((oppReLinear.hasFDerivAt (x := z)).pow 2).add ((oppImLinear.hasFDerivAt (x := z)).pow 2)
  have htwo (r : ℝ) : (2 : ℕ) • r ^ ((2 : ℕ) - 1) = 2 * r := by
    norm_num [two_nsmul, two_mul]
  convert h using 1 <;> try rfl
  erw [htwo, htwo]

/-- Source formula in the genuine affine chart. -/
theorem scalarMomentComponent_oppositeAffine (z : X) :
    scalarMomentComponent (fromAffine (1 : Fin 2) z) =
      -(1/2 : ℝ) * (1 / (1 + oppRadiusSq z)) := by
  rw [fromAffine, scalarMomentComponent_mk, homogeneousRepresentative_pivot]
  have h : (homogeneousRepresentative (1 : Fin 2) z) 0 = z 0 :=
    homogeneousRepresentative_succAbove (1 : Fin 2) z (0 : Fin 1)
  rw [h, norm_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [oppRadiusSq, oppReLinear, oppImLinear, pow_two, add_comm]

/-- Angular generator in the affine chart. -/
def oppositeAffineAngularGenerator (z : X) : X := (-Complex.I) • z

/-- The exact local differential using the pullback of the global
Fubini–Study form, with the sign and factor from b003. -/
theorem oppositeAffineMoment_differential (z v : X) :
    fderiv ℝ (fun y : X => scalarMomentComponent (fromAffine (1 : Fin 2) y)) z v =
      Form.eval₂ (Form.pullback (E := X) (F := X) (fromAffine (1 : Fin 2)) projectiveFSForm)
        z (oppositeAffineAngularGenerator z) v := by
  have hq : 1 + oppRadiusSq z ≠ 0 := by
    unfold oppRadiusSq
    nlinarith [sq_nonneg (oppReLinear z),sq_nonneg (oppImLinear z)]
  let D : X →L[ℝ] ℝ := (2 * oppReLinear z) • oppReLinear + (2 * oppImLinear z) • oppImLinear
  have hD : HasFDerivAt oppRadiusSq D z := oppRadiusSq_deriv z
  have hden : HasFDerivAt (fun x => 1 + oppRadiusSq x) D z := by
    have hh := (hasFDerivAt_const (1 : ℝ) z).add hD
    rw [zero_add] at hh
    exact hh
  have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) hq).comp z hden
  have h := hinv.const_mul (-(1/2 : ℝ))
  have he : (fun y : X => scalarMomentComponent (fromAffine (1 : Fin 2) y)) =
      (fun y : X => -(1/2 : ℝ) * (1 + oppRadiusSq y)⁻¹) := by
    funext y
    rw [scalarMomentComponent_oppositeAffine]
    exact congrArg (fun t : ℝ => -(1/2 : ℝ) * t) (one_div _)
  have hFs : Form.pullback (E := X) (F := X) (fromAffine (1 : Fin 2)) projectiveFSForm =
      fun z : X => affineDensity z • dxWedgeDy := by
    rw [projectiveFSForm_pullback_affine]
    funext z
    exact localFSRealForm_one z
  erw [he, h.fderiv,hFs]
  change _ = (affineDensity z • dxWedgeDy) ![oppositeAffineAngularGenerator z,v]
  rw [ContinuousAlternatingMap.smul_apply, dxWedgeDy_apply]
  have hf0 : 1 + ((z 0).re^2 + (z 0).im^2) ≠ 0 := by exact hq
  have hf1 : (z 0).re^2 + (z 0).im^2 + 1 ≠ 0 := by
    rw [add_comm]
    exact hf0
  simp only [D, smul_apply, smul_eq_mul,
    oppositeAffineAngularGenerator, PiLp.smul_apply, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  simp [oppReLinear, oppImLinear, oppRadiusSq, affineDensity, ContinuousLinearMap.mulLeftRight_apply]
  field_simp; ring

end CannasHarness.Smooth.Ch27CP1Moment

#print axioms CannasHarness.Smooth.Ch27CP1Moment.scalarMomentComponent_oppositeAffine
#print axioms CannasHarness.Smooth.Ch27CP1Moment.oppositeAffineMoment_differential
