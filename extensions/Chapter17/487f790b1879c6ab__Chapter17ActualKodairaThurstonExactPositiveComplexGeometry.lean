import CannasHarness.Chapter17ActualKodairaThurstonExactPositiveTwoForm
import CannasHarness.Chapter17ActualKodairaThurstonQuotientSymplecticPullback
import Mathlib.Tactic.Linarith

/-! The exact form is semipositive of complex rank one for the exhibited
complex structure. The native J is compatible with all actual chart
overlaps. No Stokes or no-Kähler-for-every-complex-structure claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

def ktActualOriginalChartIComplex : KTComplex →L[ℂ] KTComplex :=
  Complex.I • ContinuousLinearMap.id ℂ KTComplex

def ktActualOriginalChartI : KTComplex →L[ℝ] KTComplex :=
  ktActualOriginalChartIComplex.restrictScalars ℝ

def ktActualExhibitedComplexJ (q : ActualKTQuotient) :
    TangentSpace KTRealAtlasModel q →L[ℝ] TangentSpace KTRealAtlasModel q :=
  ktActualOriginalChartI

/-- Multiplication by i, expressed first on the original complex model. -/
def ktOriginalChartComplexTurn (u : KTComplex) : KTComplex := Complex.I • u

theorem ktOriginalChartComplexTurn_twice (u : KTComplex) :
    ktOriginalChartComplexTurn (ktOriginalChartComplexTurn u) = -u := by
  unfold ktOriginalChartComplexTurn
  rw [smul_smul,← pow_two,Complex.I_sq,neg_one_smul]

theorem ktActualExhibitedComplexJ_eval (q : ActualKTQuotient) (u : TangentSpace KTRealAtlasModel q) :
    ktActualExhibitedComplexJ q u = ktOriginalChartComplexTurn u := rfl

theorem ktActualExhibitedComplexJ_square (q : ActualKTQuotient) :
    (ktActualExhibitedComplexJ q).comp (ktActualExhibitedComplexJ q) =
      -ContinuousLinearMap.id ℝ (TangentSpace KTRealAtlasModel q) := by
  apply ContinuousLinearMap.ext
  intro u
  exact ktOriginalChartComplexTurn_twice u

/-- The given complex endomorphism is transported by actual derivatives of
the original overlaps, rather than merely a complex structure on a proxy. -/
theorem ktActualExhibitedComplexJ_derivative_covariance (x y : Phase)
    (w : KTComplex) (hw : w ∈ (ktComplexTransition x y).source) :
    (fderiv ℝ (ktComplexTransition x y) w).comp ktActualOriginalChartI =
      ktActualOriginalChartI.comp (fderiv ℝ (ktComplexTransition x y) w) := by
  obtain ⟨γ,hγ⟩ := ktComplexTransition_hasFDerivAt x y w hw
  rw [(hγ.restrictScalars ℝ).fderiv]
  apply ContinuousLinearMap.ext
  intro u
  change ktComplexDeckLinear (printedGammaCoordinates.symm γ) (Complex.I • u) =
    Complex.I • ktComplexDeckLinear (printedGammaCoordinates.symm γ) u
  exact map_smul (ktComplexDeckLinear (printedGammaCoordinates.symm γ)) Complex.I u

private theorem ktPositivePair_chartTurn_both (u v : KTComplex) :
    ktExactPositiveChartPair (ktOriginalChartComplexTurn u) (ktOriginalChartComplexTurn v) =
      ktExactPositiveChartPair u v := by
  simp [ktExactPositiveChartPair,ktOriginalChartComplexTurn,Complex.mul_re,Complex.mul_im]
  ring

private theorem ktPositivePair_chartTurn_right (u : KTComplex) :
    ktExactPositiveChartPair u (ktOriginalChartComplexTurn u) = u.1.re^2 + u.1.im^2 := by
  simp [ktExactPositiveChartPair,ktOriginalChartComplexTurn,Complex.mul_re,Complex.mul_im]
  ring

/-- Real type (1,1), for the actual displayed complex atlas. -/
theorem ktActualExactPositiveTwoForm_type_one_one (q : ActualKTQuotient)
    (u v : TangentSpace KTRealAtlasModel q) :
    ktActualExactPositiveTwoForm q ![ktActualExhibitedComplexJ q u,ktActualExhibitedComplexJ q v] =
      ktActualExactPositiveTwoForm q ![u,v] := by
  change ktExactPositiveChartTwoForm ![ktOriginalChartComplexTurn u,ktOriginalChartComplexTurn v] =
    ktExactPositiveChartTwoForm ![u,v]
  rw [ktExactPositiveChartTwoForm_eval,ktExactPositiveChartTwoForm_eval]
  exact ktPositivePair_chartTurn_both u v

theorem ktActualExactPositiveTwoForm_positive_value (q : ActualKTQuotient)
    (u : TangentSpace KTRealAtlasModel q) :
    ktActualExactPositiveTwoForm q ![u,ktActualExhibitedComplexJ q u] =
      (u : KTComplex).1.re^2 + (u : KTComplex).1.im^2 := by
  change ktExactPositiveChartTwoForm ![u,ktOriginalChartComplexTurn u] = _
  rw [ktExactPositiveChartTwoForm_eval]
  exact ktPositivePair_chartTurn_right u

theorem ktActualExactPositiveTwoForm_semipositive (q : ActualKTQuotient)
    (u : TangentSpace KTRealAtlasModel q) :
    0 ≤ ktActualExactPositiveTwoForm q ![u,ktActualExhibitedComplexJ q u] := by
  rw [ktActualExactPositiveTwoForm_positive_value]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem ktActualExactPositiveTwoForm_radical (q : ActualKTQuotient)
    (u : TangentSpace KTRealAtlasModel q) :
    (∀ v : TangentSpace KTRealAtlasModel q, ktActualExactPositiveTwoForm q ![u,v] = 0) ↔
      (u : KTComplex).1 = 0 := by
  constructor
  · intro h
    have h0 := h (ktActualExhibitedComplexJ q u)
    rw [ktActualExactPositiveTwoForm_positive_value] at h0
    have hr : (u : KTComplex).1.re = 0 := by
      by_contra hn
      linarith only [h0,sq_pos_of_ne_zero hn,sq_nonneg (u : KTComplex).1.im]
    have hi : (u : KTComplex).1.im = 0 := by
      by_contra hn
      linarith only [h0,sq_pos_of_ne_zero hn,sq_nonneg (u : KTComplex).1.re]
    exact Complex.ext hr hi
  · intro hu v
    change ktExactPositiveChartTwoForm ![u,v] = 0
    rw [ktExactPositiveChartTwoForm_eval]
    change ktExactPositiveChartPair u v = 0
    simp [ktExactPositiveChartPair,hu]

theorem ktActualExactPositiveTwoForm_positive_unit (q : ActualKTQuotient) :
    let u : TangentSpace KTRealAtlasModel q := ((1 : ℂ),0)
    ktActualExactPositiveTwoForm q ![u,ktActualExhibitedComplexJ q u] = 1 := by
  intro u
  rw [ktActualExactPositiveTwoForm_positive_value]
  norm_num [u]

theorem ktActualExactPositiveTwoForm_ne_zero (q : ActualKTQuotient) :
    ktActualExactPositiveTwoForm q ≠ 0 := by
  intro h
  have e := ktActualExactPositiveTwoForm_positive_unit q
  dsimp only at e
  rw [h] at e
  exact zero_ne_one e

def ktExactThetaOnPrintedCover (z : Phase) : Phase →L[ℝ] ℝ :=
  z 2 • ContinuousLinearMap.proj (3 : Fin 4) - ContinuousLinearMap.proj (1 : Fin 4)

theorem ktExactTheta_inverse_chart_pullback (w : KTComplex) :
    (ktExactThetaOnPrintedCover (ktRealCoordinates w)).comp (fderiv ℝ ktRealCoordinates w) =
      ktPositivePrimitiveCoefficient w := by
  rw [(ktRealCoordinates_hasFDerivAt w).fderiv]
  apply ContinuousLinearMap.ext
  intro u
  change (ktRealCoordinates w) 2 * (ktInverseCoordLinear w u) 3 -
    (ktInverseCoordLinear w u) 1 = _
  rw [ktInverseCoordLinear_apply,ktPositivePrimitiveCoefficient_eval]
  rfl

/-- The genuine downstairs primitive pulls back under the actual native
manifold projection derivative to literal y₁ dy₂ − dx₂ on the real cover. -/
theorem ktActualPositiveTheta_native_projection_pullback (z : Phase) :
    (ktActualPositiveTheta (ktProjection z)).comp
      (mfderiv KTRealPhaseModel KTRealAtlasModel ktProjection z) = ktExactThetaOnPrintedCover z := by
  let w := ktComplexCoordinates z
  let C := chartAt KTComplex (ktProjection z)
  let T := fderiv ℝ (C ∘ (ktComplexChart z).symm) w
  let K := fderiv ℝ ktComplexCoordinates z
  let J := fderiv ℝ ktRealCoordinates w
  have hw : w ∈ (ktComplexChart z).target :=
    ktComplexCoordinate_mem_chartTarget (ktLocalCube_self z)
  have hT : (ktPositivePrimitiveCoefficient (C (ktProjection z))).comp T =
      ktPositivePrimitiveCoefficient w := by
    have h := ktActualPositiveTheta_chart_coefficient z hw
    unfold ktActualChartFormCoefficients at h
    rw [ktRealChart_of_cover_projection] at h
    exact h
  have hP := (ktRealPreferredChartProjection_hasFDerivAt z z (ktLocalCube_self z)).fderiv
  have hI : J.comp K = ContinuousLinearMap.id ℝ Phase := ktInverseDerivative_comp_actualCoordinate z
  have hz : ktRealCoordinates w = z := ktComplexCoordinates_leftInverse z
  have hJ := ktExactTheta_inverse_chart_pullback w
  rw [hz] at hJ
  rw [ktActualProjection_mfderiv_eq_preferred_chart_derivative,hP]
  change (ktPositivePrimitiveCoefficient (C (ktProjection z))).comp (T.comp K) = _
  calc
    _ = ((ktPositivePrimitiveCoefficient (C (ktProjection z))).comp T).comp K := rfl
    _ = (ktPositivePrimitiveCoefficient w).comp K :=
      congrArg (fun f : KTComplex →L[ℝ] ℝ => f.comp K) hT
    _ = ((ktExactThetaOnPrintedCover z).comp J).comp K :=
      congrArg (fun f : KTComplex →L[ℝ] ℝ => f.comp K) hJ.symm
    _ = (ktExactThetaOnPrintedCover z).comp (J.comp K) := rfl
    _ = _ := by rw [hI,ContinuousLinearMap.comp_id]

#print axioms ktActualExhibitedComplexJ_square
#print axioms ktActualExhibitedComplexJ_derivative_covariance
#print axioms ktActualExactPositiveTwoForm_type_one_one
#print axioms ktActualExactPositiveTwoForm_positive_value
#print axioms ktActualExactPositiveTwoForm_radical
#print axioms ktActualExactPositiveTwoForm_ne_zero
#print axioms ktActualPositiveTheta_native_projection_pullback

end CannasHarness.Ch17ActualKodairaThurston
