import CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
import CannasHarness.Chapter29LiteralBookAuthorSphereFullArea

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

open Set Complex ComplexConjugate Function ContinuousLinearMap Topology
open scoped ContDiff
namespace CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea

abbrev BookCartesian3 := Fin 3 → ℝ

/-- Literal Cartesian readout of the same Euclidean sphere. The
coordinate order is the inherited x,y,physical-height order. -/
def bookSphereCartesian (p : BookRoundSphere) : BookCartesian3 :=
  fun i => p.val i

theorem bookSphereCartesian_continuous : Continuous bookSphereCartesian :=
  continuous_pi bookSphereComponent_continuous

def bookSphereTwoCharts (isSouth : Bool) : OpenPartialHomeomorph BookRoundSphere ℂ :=
  if isSouth then bookSouthSphereChart else bookNorthSphereChart

theorem bookSphereTwoCharts_target (i : Bool) : (bookSphereTwoCharts i).target = univ := by
  cases i
  · exact bookNorthSphereChart_target
  · exact bookSouthSphereChart_target

def bookSphereChartCartesian (i : Bool) (z : ℂ) : BookCartesian3 :=
  bookSphereCartesian ((bookSphereTwoCharts i).symm z)

/-- Euclidean outward area evaluation: the scalar triple product of the
actual unit radial normal and the two ambient tangent vectors. -/
def bookOutwardCartesianArea (p u v : BookCartesian3) : ℝ :=
  p 0 * (u 1 * v 2 - u 2 * v 1) -
  p 1 * (u 0 * v 2 - u 2 * v 0) +
  p 2 * (u 0 * v 1 - u 1 * v 0)

def bookNorthCartesianFormula (z : ℂ) : BookCartesian3 :=
  ![bookSphereInvScale z * z.re,bookSphereInvScale z * z.im,bookSphereInvScale z - 1]

theorem bookNorthChartCartesian_formula :
    bookSphereChartCartesian false = bookNorthCartesianFormula := by
  funext z i
  fin_cases i
  · change (bookSphereHorizontal (bookNorthSphereInverse z)).re = _
    rw [bookNorthSphereInverse_horizontal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    simp [bookNorthCartesianFormula]
  · change (bookSphereHorizontal (bookNorthSphereInverse z)).im = _
    rw [bookNorthSphereInverse_horizontal,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    simp [bookNorthCartesianFormula]
  · exact bookNorthSphereInverse_height z

/-- Actual Cartesian matrix of the south-pole half-turn. Its two sign
changes preserve the ambient orientation, rather than reverse it. -/
def bookSphereCartesianHalfTurn : BookCartesian3 →L[ℝ] BookCartesian3 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,-ContinuousLinearMap.proj 1,-ContinuousLinearMap.proj 2]

theorem bookSphereHalfTurn_cartesian (p : BookRoundSphere) :
    bookSphereCartesian (bookSphereHalfTurn p) = bookSphereCartesianHalfTurn (bookSphereCartesian p) := by
  funext i
  fin_cases i
  · exact congrArg Complex.re (bookSphereHalfTurn_horizontal p)
  · exact congrArg Complex.im (bookSphereHalfTurn_horizontal p)
  · exact bookSphereHalfTurn_height p

theorem bookSouthChartCartesian_formula :
    bookSphereChartCartesian true = bookSphereCartesianHalfTurn ∘ bookSphereChartCartesian false := by
  funext z
  exact bookSphereHalfTurn_cartesian (bookNorthSphereInverse z)

theorem bookOutwardCartesianArea_halfTurn (p u v : BookCartesian3) :
    bookOutwardCartesianArea (bookSphereCartesianHalfTurn p)
        (bookSphereCartesianHalfTurn u) (bookSphereCartesianHalfTurn v) =
      bookOutwardCartesianArea p u v := by
  change p 0 * ((-u 1) * (-v 2) - (-u 2) * (-v 1)) -
    (-p 1) * (u 0 * (-v 2) - (-u 2) * v 0) +
    (-p 2) * (u 0 * (-v 1) - (-u 1) * v 0) = _
  unfold bookOutwardCartesianArea
  ring

theorem bookSphereDenominator_contDiff : ContDiff ℝ ∞ bookRoundSphereDenominator := by
  have hr : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have h : ContDiff ℝ ∞ (fun z : ℂ => 1 + (z.re*z.re+z.im*z.im)) :=
    contDiff_const.add ((hr.mul hr).add (hi.mul hi))
  have e : (fun z : ℂ => 1 + (z.re*z.re+z.im*z.im)) = bookRoundSphereDenominator := by
    funext z
    change 1 + (z.re*z.re+z.im*z.im) = 1 + Complex.normSq z
    rw [Complex.normSq_apply]
  rwa [e] at h

theorem bookSphereScale_contDiff : ContDiff ℝ ∞ bookSphereInvScale := by
  have h := bookSphereDenominator_contDiff.inv (fun z => (bookRoundSphereDenominator_pos z).ne')
  unfold bookSphereInvScale
  simp only [div_eq_mul_inv]
  exact contDiff_const.mul h

theorem bookSphereChartCartesian_contDiff (i : Bool) :
    ContDiff ℝ ∞ (bookSphereChartCartesian i) := by
  have hn : ContDiff ℝ ∞ (bookSphereChartCartesian false) := by
    rw [bookNorthChartCartesian_formula]
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact bookSphereScale_contDiff.mul Complex.reCLM.contDiff
    · exact bookSphereScale_contDiff.mul Complex.imCLM.contDiff
    · exact bookSphereScale_contDiff.sub contDiff_const
  cases i
  · exact hn
  · rw [bookSouthChartCartesian_formula]
    exact bookSphereCartesianHalfTurn.contDiff.comp hn

def bookSphereScaleJet (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-(bookSphereInvScale z)^2) • bookSphereComplexDot z

theorem bookSphereScale_hasFDerivAt (z : ℂ) :
    HasFDerivAt bookSphereInvScale (bookSphereScaleJet z) z := by
  let d : ℂ →L[ℝ] ℝ := (2 : ℝ) • bookSphereComplexDot z
  have hd : HasFDerivAt bookRoundSphereDenominator d z := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).add (bookSphere_normSq_hasFDerivAt z)
    have e : (fun _ : ℂ => (1 : ℝ)) + (Complex.normSq : ℂ → ℝ) = bookRoundSphereDenominator := rfl
    rw [e,zero_add] at h
    exact h
  let j : ℝ →L[ℝ] ℝ :=
    toSpanSingleton ℝ (-((bookRoundSphereDenominator z)^2)⁻¹)
  have hinv : HasFDerivAt (fun t : ℝ => t⁻¹) j (bookRoundSphereDenominator z) :=
    hasFDerivAt_inv (bookRoundSphereDenominator_pos z).ne'
  have hder : HasFDerivAt (fun w : ℂ => 2 * (bookRoundSphereDenominator w)⁻¹)
      ((2 : ℝ) • j.comp d) z := (hinv.comp z hd).const_mul 2
  have he : (fun w : ℂ => 2 * (bookRoundSphereDenominator w)⁻¹) = bookSphereInvScale :=
    funext (fun w => (div_eq_mul_inv _ (bookRoundSphereDenominator w)).symm)
  have hj : ((2 : ℝ) • j.comp d) = bookSphereScaleJet z := by
    apply ContinuousLinearMap.ext
    intro u
    simp [j,d,bookSphereScaleJet,bookSphereInvScale,div_eq_mul_inv,pow_two]
    ring
  rwa [he,hj] at hder

def bookNorthCartesianJet (z : ℂ) : ℂ →L[ℝ] BookCartesian3 :=
  ContinuousLinearMap.pi ![
    bookSphereInvScale z • Complex.reCLM + z.re • bookSphereScaleJet z,
    bookSphereInvScale z • Complex.imCLM + z.im • bookSphereScaleJet z,
    bookSphereScaleJet z]

theorem bookNorthChartCartesian_hasFDerivAt (z : ℂ) :
    HasFDerivAt (bookSphereChartCartesian false) (bookNorthCartesianJet z) z := by
  rw [bookNorthChartCartesian_formula]
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · have hr : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
    exact (bookSphereScale_hasFDerivAt z).mul hr
  · have hi : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
    exact (bookSphereScale_hasFDerivAt z).mul hi
  · exact (bookSphereScale_hasFDerivAt z).sub_const 1

private theorem northJet_readout (z u : ℂ) :
    bookNorthCartesianJet z u =
      ![bookSphereInvScale z * u.re + z.re * (bookSphereScaleJet z u),
        bookSphereInvScale z * u.im + z.im * (bookSphereScaleJet z u),bookSphereScaleJet z u] := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl

private theorem outward_north_value (z u v : ℂ) :
    bookOutwardCartesianArea (bookSphereChartCartesian false z)
      (fderiv ℝ (bookSphereChartCartesian false) z u)
      (fderiv ℝ (bookSphereChartCartesian false) z v) =
      (bookSphereInvScale z)^2 * bookAuthorPlaneArea u v := by
  let a := bookSphereInvScale z
  have ha : a * (1 + (z.re * z.re + z.im * z.im)) = 2 := by
    change bookSphereInvScale z * (1 + (z.re*z.re+z.im*z.im)) = 2
    rw [← Complex.normSq_apply,bookSphereInvScale,← bookRoundSphereDenominator]
    exact div_mul_cancel₀ _ (bookRoundSphereDenominator_pos z).ne'
  rw [(bookNorthChartCartesian_hasFDerivAt z).fderiv,northJet_readout,northJet_readout,
    bookNorthChartCartesian_formula,bookAuthorPlaneArea_dxdy]
  have hy (w : ℂ) : bookSphereScaleJet z w = -a^2 * (z.re*w.re+z.im*w.im) := by
    rw [bookSphereScaleJet,smul_apply,smul_eq_mul,bookSphereComplexDot_apply,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [hy,hy]
  let A := u.re * v.im - u.im * v.re
  calc
    _ = a^2 * (a * (1 + (z.re*z.re+z.im*z.im)) - 1) * A := by
      simp only [bookOutwardCartesianArea,bookNorthCartesianFormula,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
      dsimp only [A,a]
      ring
    _ = _ := by
      rw [ha]
      change a^2 * (2 - 1) * A = a^2 * A
      ring

theorem bookSphereInvScale_sq_matches_author (z : ℂ) :
    (bookSphereInvScale z)^2 = (2 * Real.pi) * bookAuthorSphereSignedCoefficient z := by
  unfold bookSphereInvScale bookAuthorSphereSignedCoefficient
  field_simp [Real.pi_ne_zero,(bookRoundSphereDenominator_pos z).ne']

/-- Genuine copy of the round outward Cartesian area on both exact
inverse charts, at every chart point including the actual poles. -/
theorem bookSphereChart_actual_outward_area (i : Bool) (z u v : ℂ) :
    bookOutwardCartesianArea (bookSphereChartCartesian i z)
      (fderiv ℝ (bookSphereChartCartesian i) z u)
      (fderiv ℝ (bookSphereChartCartesian i) z v) =
      (2 * Real.pi) * (bookAuthorSphereSignedCoefficient z * bookAuthorPlaneArea u v) := by
  have hn := outward_north_value z u v
  rw [bookSphereInvScale_sq_matches_author,mul_assoc] at hn
  cases i
  · exact hn
  · have hc :=
      (bookSphereCartesianHalfTurn.hasFDerivAt (x := bookSphereChartCartesian false z)).comp z
        ((bookSphereChartCartesian_contDiff false).differentiable (by simp) z).hasFDerivAt
    rw [bookSouthChartCartesian_formula,hc.fderiv]
    change bookOutwardCartesianArea (bookSphereCartesianHalfTurn (bookSphereChartCartesian false z))
      (bookSphereCartesianHalfTurn (fderiv ℝ (bookSphereChartCartesian false) z u))
      (bookSphereCartesianHalfTurn (fderiv ℝ (bookSphereChartCartesian false) z v)) = _
    rw [bookOutwardCartesianArea_halfTurn]
    exact hn

#print axioms bookSphereCartesian_continuous
#print axioms bookNorthChartCartesian_formula
#print axioms bookSouthChartCartesian_formula
#print axioms bookOutwardCartesianArea_halfTurn
#print axioms bookSphereChartCartesian_contDiff
#print axioms bookSphereScale_hasFDerivAt
#print axioms bookNorthChartCartesian_hasFDerivAt
#print axioms bookSphereInvScale_sq_matches_author
#print axioms bookSphereChart_actual_outward_area
end CannasHarness.Chapter29LiteralBookSphereOutwardArea
