import CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank
import CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section

open Complex ComplexConjugate
namespace CannasHarness.Chapter29LiteralBookAuthorAmbientConnection
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase

private def realSlot (j : Fin 2) : C2 →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj j)

private def imagSlot (j : Fin 2) : C2 →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj j)

/-- The period-one covector in the literal author's ambient coordinates:
one quarter of the imaginary Hermitian pairing, not an assigned phase angle. -/
def bookAuthorAmbientConnection : C2 →L[ℝ] (C2 →L[ℝ] ℝ) :=
  (1/4 : ℝ) • (((realSlot 0).smulRight (imagSlot 0) - (imagSlot 0).smulRight (realSlot 0)) +
    ((realSlot 1).smulRight (imagSlot 1) - (imagSlot 1).smulRight (realSlot 1)))

theorem bookAuthorAmbientConnection_eval (w v : C2) :
    bookAuthorAmbientConnection w v = (1/4 : ℝ) * bookAuthorAmbientArea w v := by
  rw [bookAuthorAmbientArea_standard]
  rfl

/-- Antisymmetrizing the *derivative* of the ambient covector gives
one half of the author's unscaled ambient symplectic form. -/
theorem bookAuthorAmbientConnection_skew (u v : C2) :
    bookAuthorAmbientConnection u v - bookAuthorAmbientConnection v u =
      (1/2 : ℝ) * bookAuthorAmbientArea u v := by
  simp only [bookAuthorAmbientConnection_eval, bookAuthorAmbientArea_standard]
  ring

private theorem area_smul (a : ℂ) (w v : C2) :
    bookAuthorAmbientArea (a • w) (a • v) = Complex.normSq a * bookAuthorAmbientArea w v := by
  change bookAuthorPlaneArea (a*w 0) (a*v 0) + bookAuthorPlaneArea (a*w 1) (a*v 1) =
    Complex.normSq a * (bookAuthorPlaneArea (w 0) (v 0) + bookAuthorPlaneArea (w 1) (v 1))
  rw [bookAuthorPlaneArea_scale,bookAuthorPlaneArea_scale,mul_add]

theorem bookAuthorAmbientConnection_phase_invariant (a : BookUnitPhase) (w v : C2) :
    bookAuthorAmbientConnection (a.val • w) (a.val • v) = bookAuthorAmbientConnection w v := by
  rw [bookAuthorAmbientConnection_eval,bookAuthorAmbientConnection_eval,area_smul,
    bookPhase_normSq,one_mul]

private theorem area_scalars (a b : ℂ) (w : C2) :
    bookAuthorAmbientArea (a • w) (b • w) = bookAuthorMass w * (conj a*b).im := by
  have hn (z : ℂ) :
      (conj (a*z) * (b*z)).im = Complex.normSq z * (conj a*b).im := by
    have H : conj (a*z) * (b*z) = (Complex.normSq z : ℂ) * (conj a*b) := by
      rw [map_mul,Complex.normSq_eq_conj_mul_self]
      ring
    rw [H]
    simp [Complex.mul_im]
  change (conj (a*w 0)*(b*w 0) + conj (a*w 1)*(b*w 1)).im = _
  simp only [Complex.add_im,hn,bookAuthorMass,add_mul]

/-- Action of a variable phase at the actual level; this is the
coefficient needed for the true north/south gauge law. -/
theorem bookAuthorAmbientConnection_phase_variation (a b : ℂ) (w : BookAuthorIntervalLevel) :
    bookAuthorAmbientConnection (a • w.val) (b • w.val) =
      (2 * Real.pi)⁻¹ * (conj a*b).im := by
  rw [bookAuthorAmbientConnection_eval,area_scalars,bookAuthorMass_on_level]
  field_simp [Real.pi_ne_zero]
  ring

theorem bookAuthorAmbientConnection_vertical (w : BookAuthorIntervalLevel) :
    bookAuthorAmbientConnection w.val (bookAuthorPeriodVertical w.val) = 1 := by
  have h := bookAuthorAmbientConnection_phase_variation 1 bookAuthorPeriodRate w
  rw [one_smul,map_one,one_mul] at h
  rw [bookAuthorPeriodVertical,h]
  have ht : bookAuthorPeriodRate.im = 2 * Real.pi := by simp [bookAuthorPeriodRate,Complex.mul_im]
  rw [ht]
  exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)

#print axioms bookAuthorAmbientConnection
#print axioms bookAuthorAmbientConnection_eval
#print axioms bookAuthorAmbientConnection_skew
#print axioms bookAuthorAmbientConnection_phase_invariant
#print axioms bookAuthorAmbientConnection_phase_variation
#print axioms bookAuthorAmbientConnection_vertical
end CannasHarness.Chapter29LiteralBookAuthorAmbientConnection
