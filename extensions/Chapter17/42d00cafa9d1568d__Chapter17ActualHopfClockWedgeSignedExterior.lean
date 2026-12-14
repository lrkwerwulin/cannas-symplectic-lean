import CannasHarness.Chapter17ActualHopfClockWedgeOneTwo

/-! Actual Leibniz identity for the bundled one-by-two wedge on the
clock model. The alternating derivative is twice the ordered
Pfaffian when dA=C and the literal signed derivative of C vanishes.
This is not the old fixed-primitive Kodaira–Thurston calculation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

noncomputable section
open scoped ContDiff BigOperators

namespace CannasHarness.Ch17ActualHopf

abbrev HopfClockAltFour := HopfClockPlane [⋀^Fin 4]→L[ℝ] ℝ

def hopfClockSignedExteriorThree (B : HopfClockPlane → HopfClockAltThree)
    (z : HopfClockPlane) : HopfClockAltFour :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ B z)

def hopfClockThreeSlot (B : HopfClockPlane → HopfClockAltThree)
    (u v w z : HopfClockPlane) : ℝ := B z ![u,v,w]

private theorem hopfClockThreeSlot_fderiv
    (B : HopfClockPlane → HopfClockAltThree) (z u v w r : HopfClockPlane)
    (h : DifferentiableAt ℝ B z) :
    fderiv ℝ (hopfClockThreeSlot B u v w) z r = (fderiv ℝ B z r) ![u,v,w] := by
  let E : HopfClockAltThree →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ HopfClockPlane ℝ ![u,v,w]
  have hE := E.hasFDerivAt.comp z h.hasFDerivAt
  exact congrArg (fun L : HopfClockPlane →L[ℝ] ℝ => L r) hE.fderiv

theorem hopfClockSignedExteriorThree_slots (B : HopfClockPlane → HopfClockAltThree)
    (z a b c d : HopfClockPlane) (h : DifferentiableAt ℝ B z) :
    hopfClockSignedExteriorThree B z ![a,b,c,d] =
      fderiv ℝ (hopfClockThreeSlot B b c d) z a -
      fderiv ℝ (hopfClockThreeSlot B a c d) z b +
      fderiv ℝ (hopfClockThreeSlot B a b d) z c -
      fderiv ℝ (hopfClockThreeSlot B a b c) z d := by
  have h₀ : Fin.removeNth (0:Fin 4) ![a,b,c,d] = ![b,c,d] := by funext i; fin_cases i <;> rfl
  have h₁ : Fin.removeNth (1:Fin 4) ![a,b,c,d] = ![a,c,d] := by funext i; fin_cases i <;> rfl
  have h₂ : Fin.removeNth (2:Fin 4) ![a,b,c,d] = ![a,b,d] := by funext i; fin_cases i <;> rfl
  have h₃ : Fin.removeNth (3:Fin 4) ![a,b,c,d] = ![a,b,c] := by funext i; fin_cases i <;> rfl
  have hc0 : (![a,b,c,d] : Fin 4 → HopfClockPlane) (2:Fin 4) = c := rfl
  have hd0 : (![a,b,c,d] : Fin 4 → HopfClockPlane) (3:Fin 4) = d := rfl
  rw [hopfClockSignedExteriorThree, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_four,hopfClockThreeSlot_fderiv B z b c d a h,
    hopfClockThreeSlot_fderiv B z a c d b h,hopfClockThreeSlot_fderiv B z a b d c h,
    hopfClockThreeSlot_fderiv B z a b c d h]
  norm_num [h₀,h₁,h₂,h₃,hc0,hd0]
  ring

private def wedgeCovectorEval (u : HopfClockPlane) : HopfClockCovector →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ u

private def wedgeBilinearEval (u v : HopfClockPlane) : HopfClockBilinear →L[ℝ] ℝ :=
  (wedgeCovectorEval v).comp (ContinuousLinearMap.apply ℝ HopfClockCovector u)

theorem hopfClockWedge_scalar_product_jet (A : HopfClockPlane → HopfClockCovector)
    (C : HopfClockPlane → HopfClockBilinear) (hSkew : ∀ p u v, C p u v = -C p v u)
    (z u v w r : HopfClockPlane) (hA : DifferentiableAt ℝ A z) (hC : DifferentiableAt ℝ C z) :
    fderiv ℝ (hopfClockThreeSlot (hopfClockOneWedgeTwo A C) u v w) z r =
      (fderiv ℝ A z r u * C z v w + A z u * fderiv ℝ C z r v w) -
      (fderiv ℝ A z r v * C z u w + A z v * fderiv ℝ C z r u w) +
      (fderiv ℝ A z r w * C z u v + A z w * fderiv ℝ C z r u v) := by
  have ha (i : HopfClockPlane) :
      HasFDerivAt (fun p => A p i) ((wedgeCovectorEval i).comp (fderiv ℝ A z)) z :=
    (wedgeCovectorEval i).hasFDerivAt.comp z hA.hasFDerivAt
  have hc (i j : HopfClockPlane) :
      HasFDerivAt (fun p => C p i j) ((wedgeBilinearEval i j).comp (fderiv ℝ C z)) z := by
    let L := wedgeBilinearEval i j
    have hL : HasFDerivAt (L : HopfClockBilinear → ℝ) L (C z) :=
      ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=HopfClockBilinear) (F:=ℝ) L
    exact HasFDerivAt.comp (𝕜:=ℝ) (E:=HopfClockPlane) (F:=HopfClockBilinear) (G:=ℝ)
      (f:=C) (f':=fderiv ℝ C z) (g:=(L : HopfClockBilinear → ℝ)) (g':=L)
      z hL hC.hasFDerivAt
  have he : hopfClockThreeSlot (hopfClockOneWedgeTwo A C) u v w =
      fun p => A p u * C p v w - A p v * C p u w + A p w * C p u v :=
    funext fun p => hopfClockOneWedgeTwo_slots A C p u v w (hSkew p)
  have h := (((ha u).mul (hc v w)).sub ((ha v).mul (hc u w))).add ((ha w).mul (hc u v))
  have hd : fderiv ℝ
      (fun p => A p u * C p v w - A p v * C p u w + A p w * C p u v) z = _ := h.fderiv
  rw [he,hd]
  change (A z u * fderiv ℝ C z r v w + C z v w * fderiv ℝ A z r u) -
    (A z v * fderiv ℝ C z r u w + C z u w * fderiv ℝ A z r v) +
    (A z w * fderiv ℝ C z r u v + C z u v * fderiv ℝ A z r w) = _
  ring

def hopfClockOrderedPfaffian (C : HopfClockBilinear) (u v w s : HopfClockPlane) : ℝ :=
  C u v * C w s - C u w * C v s + C u s * C v w

theorem hopfClockWedge_exterior_two_pfaffian (A : HopfClockPlane → HopfClockCovector)
    (C : HopfClockPlane → HopfClockBilinear) (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C)
    (hSkew : ∀ p u v, C p u v = -C p v u)
    (hEq : hopfClockSignedExteriorOne A = C) (hClosed : HopfClockSignedClosed C)
    (z a b c d : HopfClockPlane) :
    hopfClockSignedExteriorThree (hopfClockOneWedgeTwo A C) z ![a,b,c,d] =
      2 * hopfClockOrderedPfaffian (C z) a b c d := by
  let J := fderiv ℝ A z
  let K := fderiv ℝ C z
  have hD (u v : HopfClockPlane) : J u v - J v u = C z u v :=
    congrArg (fun B : HopfClockPlane → HopfClockBilinear => B z u v) hEq
  have hK (u v w : HopfClockPlane) : K u v w - K v u w + K w u v = 0 := hClosed z u v w
  have hdA : DifferentiableAt ℝ A z := (hA.differentiable (by simp)) z
  have hdC : DifferentiableAt ℝ C z := (hC.differentiable (by simp)) z
  have hβ : DifferentiableAt ℝ (hopfClockOneWedgeTwo A C) z :=
    (hopfClockOneWedgeTwo_contDiff A C hA hC).differentiable (by simp) z
  rw [hopfClockSignedExteriorThree_slots _ z a b c d hβ,
    hopfClockWedge_scalar_product_jet A C hSkew z b c d a hdA hdC,
    hopfClockWedge_scalar_product_jet A C hSkew z a c d b hdA hdC,
    hopfClockWedge_scalar_product_jet A C hSkew z a b d c hdA hdC,
    hopfClockWedge_scalar_product_jet A C hSkew z a b c d hdA hdC]
  calc
    _ = (J a b - J b a) * C z c d - (J a c - J c a) * C z b d +
          (J a d - J d a) * C z b c + (J b c - J c b) * C z a d -
          (J b d - J d b) * C z a c + (J c d - J d c) * C z a b -
          A z a * (K b c d - K c b d + K d b c) +
          A z b * (K a c d - K c a d + K d a c) -
          A z c * (K a b d - K b a d + K d a b) +
          A z d * (K a b c - K b a c + K c a b) := by
            dsimp only [J,K]
            ring
    _ = _ := by
      simp only [hD,hK,mul_zero,sub_zero,add_zero,hopfClockOrderedPfaffian]
      ring

#print axioms hopfClockSignedExteriorThree_slots
#print axioms hopfClockWedge_scalar_product_jet
#print axioms hopfClockWedge_exterior_two_pfaffian

end CannasHarness.Ch17ActualHopf
