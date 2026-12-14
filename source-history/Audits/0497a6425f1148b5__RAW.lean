import CannasHarness.Chapter17ActualKodairaThurstonExactPositiveComplexGeometry
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

noncomputable section
open Function
open scoped ContDiff Manifold
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasKTExactPositiveBaseRAW

theorem raw_literal_chartwise_exactness_and_positive_signed_pairing
    (x : Phase) (w : KTComplex) (hw : w ∈ (ktComplexChart x).target) :
    ktActualChartTwoFormCoefficients ktActualExactPositiveTwoForm x w =
        ContinuousAlternatingMap.alternatizeUncurryFin
          (fderiv ℝ (ktActualPositiveThetaChartAltCoefficients x) w) ∧
      ktActualChartExteriorDerivative ktActualPositiveTheta x w ((1 : ℂ),0) (Complex.I,0) = 1 := by
  refine ⟨ktActualExactPositiveTwoForm_exact x hw,?_⟩
  rw [ktActualPositiveTheta_chart_exterior x hw]
  norm_num

theorem raw_ordinary_three_form_closedness (x : Phase) (w : KTComplex)
    (hw : w ∈ (ktComplexChart x).target) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (ktActualChartTwoFormCoefficients ktActualExactPositiveTwoForm x) w) = 0 :=
  ktActualExactPositiveTwoForm_closed x w hw

theorem raw_genuine_native_radical_and_semipositivity (q : ActualKTQuotient)
    (u : TangentSpace KTRealAtlasModel q) :
    ktActualExactPositiveTwoForm q ![u,ktActualExhibitedComplexJ q u] =
      (u : KTComplex).1.re^2+(u : KTComplex).1.im^2 ∧
    ((∀ v : TangentSpace KTRealAtlasModel q, ktActualExactPositiveTwoForm q ![u,v] = 0) ↔
      (u : KTComplex).1 = 0) :=
  ⟨ktActualExactPositiveTwoForm_positive_value q u,ktActualExactPositiveTwoForm_radical q u⟩

theorem raw_native_J_preserves_actual_exact_form (q : ActualKTQuotient)
    (u v : TangentSpace KTRealAtlasModel q) :
    ktActualExactPositiveTwoForm q ![ktActualExhibitedComplexJ q u,ktActualExhibitedComplexJ q v] =
      ktActualExactPositiveTwoForm q ![u,v] :=
  ktActualExactPositiveTwoForm_type_one_one q u v

theorem raw_genuine_cover_theta_normalization (z u : Phase) :
    ktActualPositiveTheta (ktProjection z)
      (mfderiv KTRealPhaseModel KTRealAtlasModel ktProjection z u) = z 2*u 3-u 1 := by
  have h := congrArg (fun f : Phase →L[ℝ] ℝ => f u) (ktActualPositiveTheta_native_projection_pullback z)
  exact h

#print axioms raw_literal_chartwise_exactness_and_positive_signed_pairing
#print axioms raw_ordinary_three_form_closedness
#print axioms raw_genuine_native_radical_and_semipositivity
#print axioms raw_native_J_preserves_actual_exact_form
#print axioms raw_genuine_cover_theta_normalization

end CannasKTExactPositiveBaseRAW
