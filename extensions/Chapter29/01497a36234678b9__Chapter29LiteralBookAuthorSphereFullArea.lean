import CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
import CannasHarness.Chapter29LiteralBookAuthorSphereRatios

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Complex ComplexConjugate
namespace CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets

def bookAuthorPlaneArea (u v : ℂ) : ℝ :=
  (conj u * v).im

theorem bookAuthorPlaneArea_dxdy (u v : ℂ) :
    bookAuthorPlaneArea u v = u.re * v.im - u.im * v.re := by
  simp only [bookAuthorPlaneArea,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

/-- The unscaled signed ambient form in the author's w coordinates. -/
def bookAuthorAmbientArea (u v : C2) : ℝ :=
  (bookAuthorHermitian u v).im

theorem bookAuthorAmbientArea_standard (u v : C2) :
    bookAuthorAmbientArea u v =
      (u 0).re * (v 0).im - (u 0).im * (v 0).re +
      ((u 1).re * (v 1).im - (u 1).im * (v 1).re) := by
  rw [bookAuthorAmbientArea,bookAuthorHermitian,Complex.add_im]
  exact congrArg₂ (· + ·) (bookAuthorPlaneArea_dxdy (u 0) (v 0))
    (bookAuthorPlaneArea_dxdy (u 1) (v 1))

def bookAuthorMass (w : C2) : ℝ :=
  Complex.normSq (w 0) + Complex.normSq (w 1)

theorem bookAuthorMass_on_level (w : BookAuthorIntervalLevel) :
    bookAuthorMass w.val = 2 / Real.pi := by
  apply (eq_div_iff Real.pi_ne_zero).mpr
  simpa only [bookAuthorMass,mul_comm] using bookAuthorLevel_energy w

def bookAuthorComplexDet (w u : C2) : ℂ :=
  w 0 * u 1 - w 1 * u 0

/-- Realizing the two-by-two Hermitian Gram identity at the actual
ambient point avoids any assumption that directions are slice jets. -/
theorem bookAuthorHermitian_gram (w u v : C2) :
    conj (bookAuthorHermitian w u) * bookAuthorHermitian w v +
      conj (bookAuthorComplexDet w u) * bookAuthorComplexDet w v =
      (bookAuthorMass w : ℂ) * bookAuthorHermitian u v := by
  simp only [bookAuthorMass,bookAuthorComplexDet,bookAuthorHermitian,Complex.ofReal_add,
    Complex.normSq_eq_conj_mul_self,map_add,map_mul,map_sub,Complex.conj_conj]
  ring

theorem bookAuthorGram_im_on_actual_kernel (w u v : C2)
    (hu : u ∈ BookAuthorDiagonalKernel w) (hv : v ∈ BookAuthorDiagonalKernel w) :
    bookAuthorPlaneArea (bookAuthorComplexDet w u) (bookAuthorComplexDet w v) =
      bookAuthorMass w * bookAuthorAmbientArea u v := by
  have hr : (conj (bookAuthorHermitian w u) * bookAuthorHermitian w v).im = 0 := by
    have h1 := (bookAuthorDiagonalKernel_iff w u).mp hu
    have h2 := (bookAuthorDiagonalKernel_iff w v).mp hv
    simp only [Complex.mul_im,Complex.conj_re,h1,h2,zero_mul,mul_zero,add_zero]
  have hs :
      ((bookAuthorMass w : ℂ) * bookAuthorHermitian u v).im =
        bookAuthorMass w * bookAuthorAmbientArea u v := by
    simp only [bookAuthorAmbientArea,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  simpa only [Complex.add_im,hr,zero_add,hs,bookAuthorPlaneArea] using
    congrArg Complex.im (bookAuthorHermitian_gram w u v)

theorem bookAuthorPlaneArea_scale (a u v : ℂ) :
    bookAuthorPlaneArea (a*u) (a*v) = Complex.normSq a * bookAuthorPlaneArea u v := by
  simp only [bookAuthorPlaneArea_dxdy,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

def bookAuthorSphereSignedCoefficient (z : ℂ) : ℝ :=
  2 / (Real.pi * (bookRoundSphereDenominator z)^2)

theorem bookAuthorSphereSignedCoefficient_pos (z : ℂ) :
    0 < bookAuthorSphereSignedCoefficient z :=
  div_pos (by norm_num) (mul_pos Real.pi_pos (sq_pos_of_pos (bookRoundSphereDenominator_pos z)))

private theorem mass_ratio_factor (w : C2) (hw : w 0 ≠ 0) :
    Complex.normSq (w 0) * bookRoundSphereDenominator (bookAuthorRatio 0 1 w) =
      bookAuthorMass w := by
  have hn := (Complex.normSq_pos.mpr hw).ne'
  rw [bookRoundSphereDenominator,bookAuthorRatio,Complex.normSq_div,bookAuthorMass]
  field_simp [hn]

private theorem det_fderiv_ratio (w u : C2) (hw : w 0 ≠ 0) :
    bookAuthorComplexDet w u =
      (w 0)^2 * fderiv ℝ (bookAuthorRatio 0 1) w u := by
  rw [(bookAuthorRatio_hasFDerivAt 0 1 w hw).fderiv,bookAuthorRatioJet_apply,bookAuthorComplexDet]
  field_simp [hw]

private theorem north_ratio_factor (w : BookAuthorIntervalLevel) (hw : w.val 0 ≠ 0)
    (u v : C2) (hu : u ∈ BookAuthorDiagonalKernel w.val) (hv : v ∈ BookAuthorDiagonalKernel w.val) :
    bookAuthorAmbientArea u v =
      bookAuthorSphereSignedCoefficient (bookAuthorRatio 0 1 w.val) *
        bookAuthorPlaneArea (fderiv ℝ (bookAuthorRatio 0 1) w.val u)
          (fderiv ℝ (bookAuthorRatio 0 1) w.val v) := by
  have hm := bookAuthorMass_on_level w
  have hm0 : bookAuthorMass w.val ≠ 0 := by
    rw [hm]
    positivity
  have hd := (bookRoundSphereDenominator_pos (bookAuthorRatio 0 1 w.val)).ne'
  have hR : Complex.normSq (w.val 0) =
      (2 / Real.pi) / bookRoundSphereDenominator (bookAuthorRatio 0 1 w.val) :=
    (eq_div_iff hd).mpr ((mass_ratio_factor w.val hw).trans hm)
  have hc : Complex.normSq ((w.val 0)^2) / bookAuthorMass w.val =
      bookAuthorSphereSignedCoefficient (bookAuthorRatio 0 1 w.val) := by
    rw [map_pow,hR,hm,bookAuthorSphereSignedCoefficient]
    field_simp [Real.pi_ne_zero,hd]
  have hGram := bookAuthorGram_im_on_actual_kernel w.val u v hu hv
  rw [det_fderiv_ratio w.val u hw,det_fderiv_ratio w.val v hw,bookAuthorPlaneArea_scale] at hGram
  rw [← hc,div_mul_eq_mul_div]
  exact (eq_div_iff hm0).mpr ((mul_comm _ _).trans hGram.symm)

/-- This is the north chart's exact original readout at EVERY pair of
ambient directions in the true kernel of the original dν. -/
theorem bookAuthorNorth_full_kernel_pullback (w : BookAuthorIntervalLevel)
    (hw : w.val 0 ≠ 0) (u v : C2)
    (hu : u ∈ BookAuthorDiagonalKernel w.val) (hv : v ∈ BookAuthorDiagonalKernel w.val) :
    bookAuthorAmbientArea u v =
      bookAuthorSphereSignedCoefficient (bookAuthorSphereNorthChart (bookAuthorOrbitProjection w)) *
        bookAuthorPlaneArea (fderiv ℝ (bookAuthorRatio 0 1) w.val u)
          (fderiv ℝ (bookAuthorRatio 0 1) w.val v) := by
  rw [bookAuthorSphereNorthChart_ratio w hw]
  exact north_ratio_factor w hw u v hu hv

private def swapSlots (w : C2) : C2 := ![w 1,w 0]

private theorem swapHermitian (w v : C2) :
    bookAuthorHermitian (swapSlots w) (swapSlots v) = bookAuthorHermitian w v := by
  exact add_comm _ _

private def swapAuthorLevel (w : BookAuthorIntervalLevel) : BookAuthorIntervalLevel :=
  ⟨swapSlots w.val,(bookAuthorLevel_iff_energy _).mpr (by
    change Real.pi * (Complex.normSq (w.val 1) + Complex.normSq (w.val 0)) = 2
    rw [add_comm]
    exact bookAuthorLevel_energy w)⟩

/-- Opposite-pole chart, with the SAME coefficient and sign: the
other actual ratio switches complex slots, not orientation. -/
theorem bookAuthorSouth_full_kernel_pullback (w : BookAuthorIntervalLevel)
    (hw : w.val 1 ≠ 0) (u v : C2)
    (hu : u ∈ BookAuthorDiagonalKernel w.val) (hv : v ∈ BookAuthorDiagonalKernel w.val) :
    bookAuthorAmbientArea u v =
      bookAuthorSphereSignedCoefficient (bookAuthorSphereSouthChart (bookAuthorOrbitProjection w)) *
        bookAuthorPlaneArea (fderiv ℝ (bookAuthorRatio 1 0) w.val u)
          (fderiv ℝ (bookAuthorRatio 1 0) w.val v) := by
  let w' := swapAuthorLevel w
  have hw' : w'.val 0 ≠ 0 := hw
  have hu' : swapSlots u ∈ BookAuthorDiagonalKernel w'.val :=
    (bookAuthorDiagonalKernel_iff _ _).mpr
      ((congrArg Complex.re (swapHermitian w.val u)).trans ((bookAuthorDiagonalKernel_iff _ _).mp hu))
  have hv' : swapSlots v ∈ BookAuthorDiagonalKernel w'.val :=
    (bookAuthorDiagonalKernel_iff _ _).mpr
      ((congrArg Complex.re (swapHermitian w.val v)).trans ((bookAuthorDiagonalKernel_iff _ _).mp hv))
  have harea : bookAuthorAmbientArea (swapSlots u) (swapSlots v) = bookAuthorAmbientArea u v :=
    congrArg Complex.im (swapHermitian u v)
  have hjet (t : C2) :
      fderiv ℝ (bookAuthorRatio 0 1) w'.val (swapSlots t) =
        fderiv ℝ (bookAuthorRatio 1 0) w.val t := by
    rw [(bookAuthorRatio_hasFDerivAt 0 1 w'.val hw').fderiv,
      (bookAuthorRatio_hasFDerivAt 1 0 w.val hw).fderiv,bookAuthorRatioJet_apply,bookAuthorRatioJet_apply]
    rfl
  rw [bookAuthorSphereSouthChart_ratio w hw]
  have h := north_ratio_factor w' hw' (swapSlots u) (swapSlots v) hu' hv'
  rw [harea,hjet u,hjet v] at h
  exact h

#print axioms bookAuthorAmbientArea_standard
#print axioms bookAuthorHermitian_gram
#print axioms bookAuthorGram_im_on_actual_kernel
#print axioms bookAuthorSphereSignedCoefficient_pos
#print axioms bookAuthorNorth_full_kernel_pullback
#print axioms bookAuthorSouth_full_kernel_pullback
end CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
