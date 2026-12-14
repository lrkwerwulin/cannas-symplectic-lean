import CannasHarness.Chapter25ActualSU2CorrectedMirrorFirstJet
import Mathlib.Tactic.Group

/-! The exact fixed-diagonal pair commutator and the actual conjugation
motion, both in native normalized special unitary paths. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
namespace CannasHarness.Smooth.Ch25SU2

def fixedDiagonalPhase (z : Circle) : ℂ := (z : ℂ)^2

theorem fixedDiagonalPhase_normSq (z : Circle) (w : ℂ) :
    Complex.normSq (fixedDiagonalPhase z*w) = Complex.normSq w := by
  simp only [fixedDiagonalPhase,pow_two,Complex.normSq_mul,Circle.normSq_coe,one_mul]

private theorem fixedDiagonalNormalizer (z : Circle) (w : ℂ) (t : ℝ) :
    su2CommNormalizer t (fixedDiagonalPhase z*w) = su2CommNormalizer t w := by
  rw [su2CommNormalizer,commutatorRadicand,fixedDiagonalPhase_normSq]
  rfl

theorem stockCircleTorus_conj_rationalSU2Path (z : Circle) (w : ℂ) (t : ℝ) :
    stockCircleTorus z * rationalSU2Path w t * (stockCircleTorus z)⁻¹ =
      rationalSU2Path (fixedDiagonalPhase z*w) t := by
  let D := stockCircleTorus z
  have hD : D.val * (D⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel D)
  apply Subtype.ext
  change D.val * (rationalSU2Path w t).val * (D⁻¹).val =
    (rationalSU2Path (fixedDiagonalPhase z*w) t).val
  simp only [rationalSU2Path_matrix,fixedDiagonalNormalizer,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,mul_one]
  rw [hD,stockSU2_diagonal_conjugates_transverse]
  rfl

def fixedDiagonalFirstCommPath (z : Circle) (w : ℂ) (t : ℝ) : SU2 :=
  su2PairCommutator (stockCircleTorus z,rationalSU2Path w t)

theorem fixedDiagonalFirstCommPath_eq_product (z : Circle) (w : ℂ) (t : ℝ) :
    fixedDiagonalFirstCommPath z w t =
      rationalSU2Path (fixedDiagonalPhase z*w) t * rationalSU2Path (-w) t := by
  change stockCircleTorus z*rationalSU2Path w t*(stockCircleTorus z)⁻¹*(rationalSU2Path w t)⁻¹ = _
  rw [stockCircleTorus_conj_rationalSU2Path,rationalSU2Path_neg_is_inverse]

/-- The actual conjugation of the first generator, right translated by
the inverse initial diagonal, not a supplied infinitesimal action. -/
def rightTranslatedDiagonalMotion (z : Circle) (w : ℂ) (t : ℝ) : SU2 :=
  rationalSU2Path w t*stockCircleTorus z*(rationalSU2Path w t)⁻¹*(stockCircleTorus z)⁻¹

theorem rightTranslatedDiagonalMotion_eq_product (z : Circle) (w : ℂ) (t : ℝ) :
    rightTranslatedDiagonalMotion z w t =
      rationalSU2Path w t * rationalSU2Path (-(fixedDiagonalPhase z*w)) t := by
  unfold rightTranslatedDiagonalMotion
  have h : rationalSU2Path w t*stockCircleTorus z*(rationalSU2Path w t)⁻¹*(stockCircleTorus z)⁻¹ =
      rationalSU2Path w t*(stockCircleTorus z*(rationalSU2Path w t)⁻¹*(stockCircleTorus z)⁻¹) := by
    group
  rw [h,← rationalSU2Path_neg_is_inverse,stockCircleTorus_conj_rationalSU2Path,mul_neg]

theorem fixedDiagonalFirstCommPath_offDiagonal_exact (z : Circle) (w : ℂ) (t : ℝ) :
    (fixedDiagonalFirstCommPath z w t).val 0 1 =
      (su2CommNormalizer t w : ℂ)^2*(t : ℂ)*((fixedDiagonalPhase z-1)*w) := by
  rw [fixedDiagonalFirstCommPath_eq_product]
  change (su2Frame (su2CommNormalizer t (fixedDiagonalPhase z*w) : ℂ)
    ((su2CommNormalizer t (fixedDiagonalPhase z*w) : ℂ)*(t : ℂ)*(fixedDiagonalPhase z*w)) *
    su2Frame (su2CommNormalizer t (-w) : ℂ)
      ((su2CommNormalizer t (-w) : ℂ)*(t : ℂ)*(-w))) 0 1 = _
  rw [fixedDiagonalNormalizer,su2Frame_mul]
  have hn : su2CommNormalizer t (-w) = su2CommNormalizer t w := by
    simp [su2CommNormalizer,commutatorRadicand,Complex.normSq_neg]
  simp only [su2Frame,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    hn,Complex.conj_ofReal]
  ring

theorem fixedDiagonalFirstBlock_scalar_ne_zero (z : Circle) (hz : z^2 ≠ 1) :
    fixedDiagonalPhase z-1 ≠ 0 := by
  intro h
  apply hz
  apply Circle.coe_injective
  simpa only [Circle.coe_pow,Circle.coe_one,fixedDiagonalPhase] using sub_eq_zero.mp h

theorem fixedDiagonalFirstCommPath_ne_one (z : Circle) (hz : z^2 ≠ 1)
    (w : ℂ) (hw : w ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    fixedDiagonalFirstCommPath z w t ≠ 1 := by
  intro he
  have hh := fixedDiagonalFirstCommPath_offDiagonal_exact z w t
  rw [he] at hh
  have h₀ : ((1 : SU2).val 0 1) = 0 := by simp
  rw [h₀] at hh
  have hN : (su2CommNormalizer t w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr
      (commutatorRadicand_pos t w))))
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN) ht')
    (mul_ne_zero (fixedDiagonalFirstBlock_scalar_ne_zero z hz) hw)) hh.symm

#print axioms stockCircleTorus_conj_rationalSU2Path
#print axioms fixedDiagonalFirstCommPath_eq_product
#print axioms rightTranslatedDiagonalMotion_eq_product
#print axioms fixedDiagonalFirstCommPath_offDiagonal_exact
#print axioms fixedDiagonalFirstCommPath_ne_one
end CannasHarness.Smooth.Ch25SU2
