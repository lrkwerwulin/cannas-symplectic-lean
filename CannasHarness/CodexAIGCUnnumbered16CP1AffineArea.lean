import CannasHarness.CodexAIGCUnnumbered16ProjectiveFSDescent

/-! Homework 12 item 5, printed p. 97, PDF105:b008–b010:
the real density of the actual FS form in the normalized affine chart of CP¹. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ComplexConjugate

namespace CannasHarness.Smooth.Ch16CP1AffineArea

open Ch15ProjectiveCharts Ch15Wirtinger Ch15CoordinateExtDeriv
open Ch16FubiniStudyOverlap Ch16LocalFSPositivity Ch16LocalFSKahler Ch16ProjectiveFSDescent

local notation "X" => Ch15Chart 1

/-- The true real ordered coordinate wedge dx ∧ dy, without a factorial. -/
def dxWedgeDy : X [⋀^Fin 2]→L[ℝ] ℝ :=
  Complex.reCLM.compContinuousAlternatingMap
    (orderedWedge 2 ![dx (0 : Fin 1), dy (0 : Fin 1)])

theorem dxWedgeDy_apply (v w : X) :
    dxWedgeDy ![v,w] =
      (v 0).re * (w 0).im - (v 0).im * (w 0).re := by
  change (orderedWedge 2 ![dx (0 : Fin 1), dy (0 : Fin 1)] ![v,w]).re = _
  rw [orderedWedge_apply_det, Matrix.det_fin_two]
  simp [Complex.mul_re, Complex.sub_re]

/-- The positive coefficient of the ordered real coordinate wedge. -/
def affineDensity (z : X) : ℝ := (((z 0).re^2 + (z 0).im^2 + 1)^2)⁻¹

private theorem den_eq (z : X) :
    den z = (z 0).re^2 + (z 0).im^2 + 1 := by
  unfold den
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem inner_one (v w : X) :
    inner ℂ v w = conj (v 0) * w 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  exact mul_comm _ _

theorem hermitianKernel_one (z v w : X) :
    hermitianKernel z v w = (conj (v 0) * w 0) / (den z : ℂ)^2 := by
  unfold hermitianKernel
  rw [inner_one, inner_one, inner_one]
  have hz : (z 0) * conj (z 0) = (den z : ℂ) - 1 := by
    rw [Complex.mul_conj]
    unfold den
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Complex.sq_norm]
    push_cast
    ring
  rw [show (conj (v 0) * z 0) * (conj (z 0) * w 0) =
      (conj (v 0) * w 0) * ((z 0) * conj (z 0)) by ring, hz]
  have hd : (den z : ℂ) ≠ 0 := by exact_mod_cast (den_pos z).ne'
  field_simp
  ring

theorem localFSRealForm_one (z : X) :
    localFSRealForm z = affineDensity z • dxWedgeDy := by
  ext a
  have ha : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl
  rw [ha, ContinuousAlternatingMap.smul_apply, dxWedgeDy_apply]
  change (localFSForm z ![a 0,a 1]).re = _
  rw [localFSForm_pair, Complex.ofReal_re, hermitianKernel_one]
  rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, den_eq]
  unfold affineDensity
  simp only [mul_zero, zero_add, smul_eq_mul]
  ring

/-- On the whole actual normalized chart U₀ of projective space, the pullback
is precisely dx ∧ dy/(x²+y²+1)² in the book's convention. -/
theorem projectiveFSForm_pullback_zero :
    Form.pullback (E := X) (F := X) (fromAffine (0 : Fin 2)) projectiveFSForm =
      fun z : X => affineDensity z • dxWedgeDy := by
  rw [projectiveFSForm_pullback_affine]
  funext z
  exact localFSRealForm_one z

#print axioms dxWedgeDy_apply
#print axioms hermitianKernel_one
#print axioms localFSRealForm_one
#print axioms projectiveFSForm_pullback_zero

end CannasHarness.Smooth.Ch16CP1AffineArea
