import CannasHarness.Chapter17ActualKodairaThurstonQuotientSymplecticPullback
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Function
open scoped ContDiff Manifold
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasKTActualTwoFormRAW

theorem raw_actual_projection_native_derivative_pairing (z u v : Phase) :
    ktActualQuotientCanonicalTwoForm (ktProjection z)
      ![mfderiv KTRealPhaseModel KTRealAtlasModel ktProjection z u,
        mfderiv KTRealPhaseModel KTRealAtlasModel ktProjection z v] =
      u 0*v 2-u 2*v 0 + (u 1*v 3-u 3*v 1) := by
  have h := congrArg (fun B : Phase [⋀^Fin 2]→L[ℝ] ℝ => B ![u,v])
    (ktActualQuotientCanonicalTwoForm_native_projection_pullback z)
  exact h

theorem raw_literal_two_form_closed_by_alternating_the_actual_chart_derivative
    (x : Phase) (w : KTComplex) (hw : w ∈ (ktComplexChart x).target) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (ktActualChartTwoFormCoefficients ktActualQuotientCanonicalTwoForm x) w) = 0 :=
  ktActualQuotientCanonicalTwoForm_closed x w hw

theorem raw_no_radical_on_the_same_native_quotient (q : ActualKTQuotient)
    (u : TangentSpace KTRealAtlasModel q)
    (h : ∀ v : TangentSpace KTRealAtlasModel q, ktActualQuotientCanonicalTwoForm q ![u,v] = 0) :
    u = 0 :=
  ktActualQuotientCanonicalTwoForm_nondegenerate q u h

theorem raw_signed_unit_pair_in_every_actual_chart (x : Phase) (w : KTComplex)
    (hw : w ∈ (ktComplexChart x).target) :
    ktActualChartTwoFormCoefficients ktActualQuotientCanonicalTwoForm x w
      ![((1 : ℂ),0),((0 : ℂ),-Complex.I)] = 1 := by
  rw [ktActualQuotientCanonicalTwoForm_chart_coefficients x hw,ktCanonicalTwoFormInChart_eval]
  norm_num [ktCanonicalChartPair]

#print axioms raw_actual_projection_native_derivative_pairing
#print axioms raw_literal_two_form_closed_by_alternating_the_actual_chart_derivative
#print axioms raw_no_radical_on_the_same_native_quotient
#print axioms raw_signed_unit_pair_in_every_actual_chart

end CannasKTActualTwoFormRAW
