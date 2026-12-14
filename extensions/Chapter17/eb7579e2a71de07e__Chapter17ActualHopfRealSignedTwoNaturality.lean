import CannasHarness.Chapter17ActualHopfRealSignedExteriorNaturality

/-! Signed exterior naturality for a genuine dependent pairing in
two different real coordinate models. Both derivative slots matter.
The second-derivative terms cancel by actual Fréchet symmetry and
the pairing's skewness. No stock exterior-form engine is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

noncomputable section
open Function
open scoped ContDiff

namespace CannasHarness.Ch17ActualHopf

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev HopfRealBilinear (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

def hopfRealSignedTwoExterior (B : E → HopfRealBilinear E) (z u v w : E) : ℝ :=
  fderiv ℝ B z u v w - fderiv ℝ B z v u w + fderiv ℝ B z w u v

def HopfRealSignedTwoClosedAt (B : E → HopfRealBilinear E) (z : E) : Prop :=
  ∀ u v w, hopfRealSignedTwoExterior B z u v w = 0

def hopfRealPlainPullTwo (B : F → HopfRealBilinear F) (T : E → F) (z : E) :
    HopfRealBilinear E :=
  (B (T z)).bilinearComp (fderiv ℝ T z) (fderiv ℝ T z)

private def hopfRealFlip (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (U →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] U →L[ℝ] ℝ) :=
  (ContinuousLinearMap.flipₗᵢ ℝ U V ℝ).toLinearIsometry.toContinuousLinearMap

theorem hopfRealPlainPullTwo_contDiffAt (B : F → HopfRealBilinear F) (T : E → F) (z : E)
    (hT : ContDiffAt ℝ ∞ T z) (hB : ContDiffAt ℝ ∞ B (T z)) :
    ContDiffAt ℝ ∞ (hopfRealPlainPullTwo B T) z := by
  let D := fderiv ℝ T
  let M := fun y : E => (B (T y)).comp (D y)
  let N := fun y : E => (hopfRealFlip E F (M y)).comp (D y)
  have hD : ContDiffAt ℝ ∞ D z := hT.fderiv_right (by simp)
  have hM : ContDiffAt ℝ ∞ M z := (hB.comp z hT).clm_comp hD
  have hRf : ContDiff ℝ ∞ (hopfRealFlip E F : (E →L[ℝ] F →L[ℝ] ℝ) → (F →L[ℝ] E →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=E →L[ℝ] F →L[ℝ] ℝ)
      (F:=F →L[ℝ] E →L[ℝ] ℝ) (n:=∞) (hopfRealFlip E F)
  have hLf : ContDiff ℝ ∞ (hopfRealFlip E E : HopfRealBilinear E → HopfRealBilinear E) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=HopfRealBilinear E)
      (F:=HopfRealBilinear E) (n:=∞) (hopfRealFlip E E)
  have hRm : ContDiffAt ℝ ∞ (fun y : E => hopfRealFlip E F (M y)) z :=
    hRf.contDiffAt.comp z hM
  have hN : ContDiffAt ℝ ∞ N z := hRm.clm_comp hD
  change ContDiffAt ℝ ∞ (fun y : E => hopfRealFlip E E (N y)) z
  exact hLf.contDiffAt.comp z hN

theorem hopfRealPlainPullTwo_true_fderiv_slots (B : F → HopfRealBilinear F)
    (T : E → F) (z u v w : E)
    (hT : ContDiffAt ℝ 2 T z) (hB : DifferentiableAt ℝ B (T z)) :
    let D := fderiv ℝ T z
    let H := fderiv ℝ (fderiv ℝ T) z
    fderiv ℝ (hopfRealPlainPullTwo B T) z u v w =
      (B (T z)) (D v) (H u w) + ((B (T z)) (H u v) (D w) +
        fderiv ℝ B (T z) (D u) (D v) (D w)) := by
  have hT' : ContDiffAt ℝ 1 (fderiv ℝ T) z := hT.fderiv_right (by norm_num)
  have hD := (hT'.differentiableAt (by simp)).hasFDerivAt
  have hT0 : HasFDerivAt T (fderiv ℝ T z) z :=
    (hT.differentiableAt (by simp)).hasFDerivAt
  have hJ : HasFDerivAt (B ∘ T) ((fderiv ℝ B (T z)).comp (fderiv ℝ T z)) z :=
    HasFDerivAt.comp (𝕜:=ℝ) (E:=E) (F:=F) (G:=HopfRealBilinear F)
      (f:=T) (g:=B) z hB.hasFDerivAt hT0
  have h₁ := hJ.clm_comp hD
  have hR : HasFDerivAt (hopfRealFlip E F) (hopfRealFlip E F) ((B (T z)).comp (fderiv ℝ T z)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=E →L[ℝ] F →L[ℝ] ℝ)
      (F:=F →L[ℝ] E →L[ℝ] ℝ) (hopfRealFlip E F)
  have h₂ := HasFDerivAt.comp (𝕜:=ℝ) (E:=E) (F:=E →L[ℝ] F →L[ℝ] ℝ)
    (G:=F →L[ℝ] E →L[ℝ] ℝ) z hR h₁
  have h₃ := h₂.clm_comp hD
  have hL : HasFDerivAt (hopfRealFlip E E) (hopfRealFlip E E)
      ((hopfRealFlip E F ((B (T z)).comp (fderiv ℝ T z))).comp (fderiv ℝ T z)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=HopfRealBilinear E)
      (F:=HopfRealBilinear E) (hopfRealFlip E E)
  have h₄ := HasFDerivAt.comp (𝕜:=ℝ) (E:=E) (F:=HopfRealBilinear E)
    (G:=HopfRealBilinear E) z hL h₃
  exact congrArg (fun L : E →L[ℝ] HopfRealBilinear E => L u v w) h₄.fderiv

theorem hopfReal_signed_two_exterior_natural (B : F → HopfRealBilinear F)
    (T : E → F) (z u v w : E)
    (hT : ContDiffAt ℝ 2 T z) (hB : DifferentiableAt ℝ B (T z))
    (hSkew : ∀ a b, B (T z) a b = -B (T z) b a) :
    let D := fderiv ℝ T z
    hopfRealSignedTwoExterior (hopfRealPlainPullTwo B T) z u v w =
      hopfRealSignedTwoExterior B (T z) (D u) (D v) (D w) := by
  have hs := hT.isSymmSndFDerivAt (by simp)
  unfold hopfRealSignedTwoExterior
  rw [hopfRealPlainPullTwo_true_fderiv_slots B T z u v w hT hB,
    hopfRealPlainPullTwo_true_fderiv_slots B T z v u w hT hB,
    hopfRealPlainPullTwo_true_fderiv_slots B T z w u v hT hB]
  dsimp only
  rw [hs.eq v u,hs.eq w u,hs.eq w v]
  linarith only [hSkew (fderiv ℝ T z v) (fderiv ℝ (fderiv ℝ T) z u w)]

theorem hopfReal_signed_two_closed_pullback_at (B : F → HopfRealBilinear F)
    (T : E → F) (z : E) (hT : ContDiffAt ℝ 2 T z) (hB : DifferentiableAt ℝ B (T z))
    (hSkew : ∀ a b, B (T z) a b = -B (T z) b a)
    (hClosed : HopfRealSignedTwoClosedAt B (T z)) :
    HopfRealSignedTwoClosedAt (hopfRealPlainPullTwo B T) z := by
  intro u v w
  rw [hopfReal_signed_two_exterior_natural B T z u v w hT hB hSkew]
  exact hClosed _ _ _

#print axioms hopfRealPlainPullTwo_contDiffAt
#print axioms hopfRealPlainPullTwo_true_fderiv_slots
#print axioms hopfReal_signed_two_exterior_natural
#print axioms hopfReal_signed_two_closed_pullback_at

end CannasHarness.Ch17ActualHopf
