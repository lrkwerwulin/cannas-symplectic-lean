import CannasHarness.CodexAIGCUnnumbered27CP1MomentImage
import CannasHarness.CodexAIGCUnnumbered16CP1AffineArea

/-! §27.3, physical p.180 b003: the Hamiltonian differential on the
actual normalized affine chart. The angular generator has speed one. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27CP1Moment

open Ch15ProjectiveCharts Ch16CP1AffineArea Ch16ProjectiveFSDescent
local notation "X" => Ch15Chart 1

private def reLinear : X →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : X →L[ℂ] ℂ).restrictScalars ℝ)

private def imLinear : X →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : X →L[ℂ] ℂ).restrictScalars ℝ)

private def radiusSq (z : X) : ℝ := (reLinear z)^2 + (imLinear z)^2

private theorem radiusSq_deriv (z : X) :
    HasFDerivAt radiusSq
      ((2 * reLinear z) • reLinear + (2 * imLinear z) • imLinear) z := by
  have h := ((reLinear.hasFDerivAt (x := z)).pow 2).add ((imLinear.hasFDerivAt (x := z)).pow 2)
  have htwo (r : ℝ) : (2 : ℕ) • r ^ ((2 : ℕ) - 1) = 2 * r := by
    norm_num [two_nsmul, two_mul]
  convert h using 1 <;> try rfl
  erw [htwo, htwo]

/-- Source formula in the genuine affine chart. -/
theorem scalarMomentComponent_affine (z : X) :
    scalarMomentComponent (fromAffine (0 : Fin 2) z) =
      -(1/2 : ℝ) * (radiusSq z / (1 + radiusSq z)) := by
  rw [fromAffine, scalarMomentComponent_mk, homogeneousRepresentative_pivot]
  have h : (homogeneousRepresentative (0 : Fin 2) z) 1 = z 0 :=
    homogeneousRepresentative_succAbove (0 : Fin 2) z (0 : Fin 1)
  rw [h, Complex.sq_norm, Complex.normSq_apply, norm_one, one_pow]
  simp [radiusSq, reLinear, imLinear, pow_two]

/-- Angular generator in the affine chart. -/
def affineAngularGenerator (z : X) : X := Complex.I • z

/-- The exact local differential using the pullback of the global
Fubini–Study form, with the sign and factor from b003. -/
theorem affineMoment_differential (z v : X) :
    fderiv ℝ (fun y : X => scalarMomentComponent (fromAffine (0 : Fin 2) y)) z v =
      Form.eval₂ (Form.pullback (E := X) (F := X) (fromAffine (0 : Fin 2)) projectiveFSForm)
        z (affineAngularGenerator z) v := by
  have hq : 1 + radiusSq z ≠ 0 := by
    unfold radiusSq
    nlinarith [sq_nonneg (reLinear z),sq_nonneg (imLinear z)]
  let D : X →L[ℝ] ℝ := (2 * reLinear z) • reLinear + (2 * imLinear z) • imLinear
  have hD : HasFDerivAt radiusSq D z := radiusSq_deriv z
  have hden : HasFDerivAt (fun x => 1 + radiusSq x) D z := by
    have hh := (hasFDerivAt_const (1 : ℝ) z).add hD
    rw [zero_add] at hh
    exact hh
  have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) hq).comp z hden
  have h := (hD.mul hinv).const_mul (-(1/2 : ℝ))
  have he : (fun y : X => scalarMomentComponent (fromAffine (0 : Fin 2) y)) =
      (fun y : X => -(1/2 : ℝ) * (radiusSq y * (1 + radiusSq y)⁻¹)) := by
    funext y
    rw [scalarMomentComponent_affine]
    exact congrArg (fun t : ℝ => -(1/2 : ℝ) * t) (div_eq_mul_inv _ _)
  erw [he, h.fderiv, projectiveFSForm_pullback_zero]
  change _ = (affineDensity z • dxWedgeDy) ![affineAngularGenerator z,v]
  rw [ContinuousAlternatingMap.smul_apply, dxWedgeDy_apply]
  have hf0 : 1 + ((z 0).re^2 + (z 0).im^2) ≠ 0 := by exact hq
  have hf1 : (z 0).re^2 + (z 0).im^2 + 1 ≠ 0 := by
    rw [add_comm]
    exact hf0
  simp only [D, zero_add, add_apply, smul_apply, smul_eq_mul,
    affineAngularGenerator, PiLp.smul_apply, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  simp [reLinear, imLinear, radiusSq, affineDensity, ContinuousLinearMap.mulLeftRight_apply]
  field_simp; ring

end CannasHarness.Smooth.Ch27CP1Moment

#print axioms CannasHarness.Smooth.Ch27CP1Moment.scalarMomentComponent_affine
#print axioms CannasHarness.Smooth.Ch27CP1Moment.affineMoment_differential
