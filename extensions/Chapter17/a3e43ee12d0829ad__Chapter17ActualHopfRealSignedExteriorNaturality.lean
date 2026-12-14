import CannasHarness.Chapter17ActualHopfCorrectedClockExterior

/-! The signed exterior of a pulled continuous covector on the actual
real clock model is the pullback of its signed exterior. Its square is
zero by symmetry of the genuine second Fréchet derivative. These
claims do not use a stock exterior operator or integration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

noncomputable section
open Function
open scoped ContDiff

namespace CannasHarness.Ch17ActualHopf

def hopfPlainPullCovector (A : HopfClockPlane → HopfClockCovector)
    (T : HopfClockPlane → HopfClockPlane) (z : HopfClockPlane) : HopfClockCovector :=
  (A (T z)).comp (fderiv ℝ T z)

def hopfPlainPullBilinear (B : HopfClockPlane → HopfClockBilinear)
    (T : HopfClockPlane → HopfClockPlane) (z : HopfClockPlane) : HopfClockBilinear :=
  (B (T z)).bilinearComp (fderiv ℝ T z) (fderiv ℝ T z)

theorem hopfPlainPullCovector_contDiffAt (A : HopfClockPlane → HopfClockCovector)
    (T : HopfClockPlane → HopfClockPlane) (z : HopfClockPlane)
    (hT : ContDiffAt ℝ ∞ T z) (hA : ContDiffAt ℝ ∞ A (T z)) :
    ContDiffAt ℝ ∞ (hopfPlainPullCovector A T) z :=
  (hA.comp z hT).clm_comp (hT.fderiv_right (by simp))

/-- The actual covector on both derivative slots, including the
second derivative of the genuine coordinate map. -/
theorem hopfPlainPullCovector_true_fderiv_slots (A : HopfClockPlane → HopfClockCovector)
    (T : HopfClockPlane → HopfClockPlane) (z u v : HopfClockPlane)
    (hT : ContDiffAt ℝ 2 T z) (hA : DifferentiableAt ℝ A (T z)) :
    fderiv ℝ (hopfPlainPullCovector A T) z u v =
      A (T z) (fderiv ℝ (fderiv ℝ T) z u v) +
        fderiv ℝ A (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) := by
  have hT' : ContDiffAt ℝ 1 (fderiv ℝ T) z := hT.fderiv_right (by norm_num)
  have hD := (hT'.differentiableAt (by simp)).hasFDerivAt
  have hJ := hA.hasFDerivAt.comp z (hT.differentiableAt (by simp)).hasFDerivAt
  have h := hJ.clm_comp hD
  exact congrArg (fun L : HopfClockPlane →L[ℝ] HopfClockCovector => L u v) h.fderiv

theorem hopfSignedExteriorOne_plain_pull_naturality (A : HopfClockPlane → HopfClockCovector)
    (T : HopfClockPlane → HopfClockPlane) (z : HopfClockPlane)
    (hT : ContDiffAt ℝ 2 T z) (hA : DifferentiableAt ℝ A (T z)) :
    hopfClockSignedExteriorOne (hopfPlainPullCovector A T) z =
      hopfPlainPullBilinear (hopfClockSignedExteriorOne A) T z := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hs := hT.isSymmSndFDerivAt (by simp)
  have h₂ := congrArg (A (T z)) (hs.eq u v)
  rw [hopfClockSignedExteriorOne_slots,hopfPlainPullCovector_true_fderiv_slots A T z u v hT hA,
    hopfPlainPullCovector_true_fderiv_slots A T z v u hT hA]
  change A (T z) (fderiv ℝ (fderiv ℝ T) z u v) +
      fderiv ℝ A (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) -
        (A (T z) (fderiv ℝ (fderiv ℝ T) z v u) +
          fderiv ℝ A (T z) (fderiv ℝ T z v) (fderiv ℝ T z u)) =
    fderiv ℝ A (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) -
      fderiv ℝ A (T z) (fderiv ℝ T z v) (fderiv ℝ T z u)
  linarith only [h₂]

def hopfClockRealBilinearFlip : HopfClockBilinear →L[ℝ] HopfClockBilinear :=
  (ContinuousLinearMap.flipₗᵢ ℝ HopfClockPlane HopfClockPlane ℝ).toLinearIsometry.toContinuousLinearMap

theorem hopfClockSignedExteriorOne_real_smooth (A : HopfClockPlane → HopfClockCovector)
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (hopfClockSignedExteriorOne A) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ A) := hA.fderiv_right (by simp)
  have hf : ContDiff ℝ ∞ (hopfClockRealBilinearFlip : HopfClockBilinear → HopfClockBilinear) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=HopfClockBilinear) (F:=HopfClockBilinear)
      (n:=∞) hopfClockRealBilinearFlip
  change ContDiff ℝ ∞ (fun p => fderiv ℝ A p - hopfClockRealBilinearFlip (fderiv ℝ A p))
  exact h.sub (hf.comp h)

theorem hopfClockSignedExteriorOne_real_second_jet (A : HopfClockPlane → HopfClockCovector)
    (z u v w : HopfClockPlane) (hA : ContDiffAt ℝ 2 A z) :
    fderiv ℝ (hopfClockSignedExteriorOne A) z u v w =
      fderiv ℝ (fderiv ℝ A) z u v w - fderiv ℝ (fderiv ℝ A) z u w v := by
  have hA' : ContDiffAt ℝ 1 (fderiv ℝ A) z := hA.fderiv_right (by norm_num)
  have hJ := (hA'.differentiableAt (by simp)).hasFDerivAt
  have h := hJ.fun_sub (hopfClockRealBilinearFlip.hasFDerivAt.comp z hJ)
  exact congrArg (fun L : HopfClockPlane →L[ℝ] HopfClockBilinear => L u v w) h.fderiv

/-- Not a declaration about a supplied operator: the literal signed sum
of the four-variable second derivatives cancels by the actual Hessian. -/
theorem hopfClockSignedExteriorOne_real_square_zero (A : HopfClockPlane → HopfClockCovector)
    (hA : ContDiff ℝ ∞ A) : HopfClockSignedClosed (hopfClockSignedExteriorOne A) := by
  intro z u v w
  have h₂ : ContDiffAt ℝ 2 A z := contDiffAt_infty.1 (hA.contDiffAt (x:=z)) 2
  have hs := h₂.isSymmSndFDerivAt (by simp)
  have huv := congrArg (fun C : HopfClockCovector => C w) (hs.eq u v)
  have huw := congrArg (fun C : HopfClockCovector => C v) (hs.eq u w)
  have hvw := congrArg (fun C : HopfClockCovector => C u) (hs.eq v w)
  rw [hopfClockSignedExteriorOne_real_second_jet A z u v w h₂,
    hopfClockSignedExteriorOne_real_second_jet A z v u w h₂,
    hopfClockSignedExteriorOne_real_second_jet A z w u v h₂]
  linarith only [huv,huw,hvw]

#print axioms hopfPlainPullCovector_true_fderiv_slots
#print axioms hopfSignedExteriorOne_plain_pull_naturality
#print axioms hopfClockSignedExteriorOne_real_smooth
#print axioms hopfClockSignedExteriorOne_real_second_jet
#print axioms hopfClockSignedExteriorOne_real_square_zero

end CannasHarness.Ch17ActualHopf
