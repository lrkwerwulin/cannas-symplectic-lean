import CannasHarness.Chapter30ActualMultivariateCoefficientIntegration
import Mathlib.MeasureTheory.Measure.Prod

/-! Tonelli for the literal vector moment-coordinate product,
combined with actual finite-coefficient Bochner integration.
The compact native chart calculation still must supply the
physical pushforward identification and nonnegative coefficients. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

theorem book_actual_product_withDensity_marginal {D T : Type*}
    [MeasurableSpace D] [MeasurableSpace T]
    (μ : Measure D) [SFinite μ] (ν : Measure T) [SFinite ν]
    (f : D×T→ℝ≥0∞) (hf : Measurable f) :
    Measure.map (Prod.snd : D×T→T) ((μ.prod ν).withDensity f)=
      ν.withDensity (fun t => ∫⁻ x,f (x,t) ∂μ) := by
  let h : T→ℝ≥0∞ := fun t => ∫⁻ x,f (x,t) ∂μ
  refine Measure.ext fun s hs => ?_
  have hP : MeasurableSet ((Prod.snd : D×T→T) ⁻¹' s) := measurable_snd hs
  rw [Measure.map_apply measurable_snd hs,withDensity_apply f hP,withDensity_apply h hs,
    ←lintegral_indicator hP,←lintegral_indicator hs,
    lintegral_prod_symm' _ (hf.indicator hP)]
  apply lintegral_congr
  intro t
  by_cases ht : t∈s
  · have he : (fun x : D => ((Prod.snd : D×T→T) ⁻¹' s).indicator f (x,t))=(fun x => f (x,t)) :=
      funext fun x => indicator_of_mem (show (x,t)∈(Prod.snd : D×T→T) ⁻¹' s from ht) f
    rw [he,indicator_of_mem ht]
  · have he : (fun x : D => ((Prod.snd : D×T→T) ⁻¹' s).indicator f (x,t))=0 :=
      funext fun x => indicator_of_notMem (show (x,t)∉(Prod.snd : D×T→T) ⁻¹' s from ht) f
    rw [he,indicator_of_notMem ht]
    exact lintegral_zero

theorem book_actual_product_multivariate_polynomial_marginal
    {D I : Type*} [MeasurableSpace D] [Fintype I] [DecidableEq I]
    (μ : Measure D) [SFinite μ] (ν : Measure (I→ℝ)) [SFinite ν]
    (d : ℕ) (q : D→MvPolynomial I ℝ)
    (hD : ∀ᵐ x ∂μ,(q x).totalDegree≤d)
    (hI : ∀ m∈bookVectorDegreeIndices d,Integrable (fun x => (q x).coeff m) μ)
    (hF : Measurable (fun p : D×(I→ℝ) => ENNReal.ofReal (MvPolynomial.eval p.2 (q p.1))))
    (hP : ∀ᵐ t ∂ν,∀ᵐ x ∂μ,0≤MvPolynomial.eval t (q x)) :
    ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤d ∧
      (∀ t, (∫ x, MvPolynomial.eval t (q x) ∂μ)=MvPolynomial.eval t Q) ∧
      (∀ᵐ t ∂ν,0≤MvPolynomial.eval t Q) ∧
      Measure.map (Prod.snd : (D×(I→ℝ))→I→ℝ)
        ((μ.prod ν).withDensity (fun p => ENNReal.ofReal (MvPolynomial.eval p.2 (q p.1))))=
        ν.withDensity (fun t => ENNReal.ofReal (MvPolynomial.eval t Q)) := by
  obtain ⟨Q,hQ,hE⟩ := book_integral_actual_multivariate_polynomial μ d q hD hI
  refine ⟨Q,hQ,fun t => (hE t).2,?_,?_⟩
  · filter_upwards [hP] with t ht
    rw [←(hE t).2]
    exact integral_nonneg_of_ae ht
  · rw [book_actual_product_withDensity_marginal μ ν _ hF]
    apply withDensity_congr_ae
    filter_upwards [hP] with t ht
    rw [←ofReal_integral_eq_lintegral_ofReal (hE t).1 ht,(hE t).2]

#print axioms book_actual_product_withDensity_marginal
#print axioms book_actual_product_multivariate_polynomial_marginal
end CannasHarness.Smooth.Ch30BookCircle
