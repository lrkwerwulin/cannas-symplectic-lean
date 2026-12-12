import CannasHarness.Chapter19ActualFirstVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19ActualVariationByParts
open Ch19ActualFirstVariation
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

def positionCovector (F : A × A → ℝ) (z : A × A) : A →L[ℝ] ℝ := fderiv ℝ (fun x : A => F (x, z.2)) z.1
def velocityCovector (F : A × A → ℝ) (z : A × A) : A →L[ℝ] ℝ := fderiv ℝ (fun v : A => F (z.1, v)) z.2

theorem positionCovector_eq_full (F : A × A → ℝ) (z : A × A) (hF : DifferentiableAt ℝ F z) :
    positionCovector F z = (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ A A) := by
  have h := hF.hasFDerivAt.comp z.1 ((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1))
  simpa only [positionCovector, Function.comp_def, id_eq, ContinuousLinearMap.inl] using h.fderiv

theorem velocityCovector_eq_full (F : A × A → ℝ) (z : A × A) (hF : DifferentiableAt ℝ F z) :
    velocityCovector F z = (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ A A) := by
  have h := hF.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
  simpa only [velocityCovector, Function.comp_def, id_eq, ContinuousLinearMap.inr] using h.fderiv

/-- Actual position/velocity covectors are jointly smooth on the real
coordinate phase region, not assumed to have time derivatives. -/
theorem partial_covectors_contDiffOn (U : Set A) (F : A × A → ℝ) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A))) :
    ContDiffOn ℝ ∞ (positionCovector F) (U ×ˢ (univ : Set A)) ∧
      ContDiffOn ℝ ∞ (velocityCovector F) (U ×ˢ (univ : Set A)) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ (univ : Set A)) := hF.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)
  constructor
  · apply (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inl ℝ A A))).congr
    intro z hz
    exact positionCovector_eq_full F z (((hF.differentiableOn (by simp)) z hz).differentiableAt ((hU.prod isOpen_univ).mem_nhds hz))
  · apply (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ A A))).congr
    intro z hz
    exact velocityCovector_eq_full F z (((hF.differentiableOn (by simp)) z hz).differentiableAt ((hU.prod isOpen_univ).mem_nhds hz))

theorem phase_contDiffOn (γ : ℝ → A) (a b : ℝ) (hab : a < b) (hg : ContDiffOn ℝ ∞ γ (Icc a b)) :
    ContDiffOn ℝ ∞ (phase γ a b) (Icc a b) :=
  hg.prodMk (hg.derivWithin (uniqueDiffOn_Icc hab) (by simp))

/-- Native integration by parts for a genuine smooth covector curve and
a genuine endpoint-zero vector curve, with the printed FIXED c(t) in
the differentiated covector pairing. -/
theorem actual_covector_integration_by_parts (Q : ℝ → A →L[ℝ] ℝ) (c : ℝ → A) (a b : ℝ)
    (hab : a < b) (hQ : ContDiffOn ℝ ∞ Q (Icc a b)) (hc : IsEndpointVariationField c a b) :
    (∫ t in a..b, Q t (derivWithin c (Icc a b) t)) =
      -(∫ t in a..b, derivWithin (fun s => Q s (c t)) (Icc a b) t) := by
  let Q' := derivWithin Q (Icc a b)
  let c' := derivWithin c (Icc a b)
  have hu := uniqueDiffOn_Icc hab
  have hQ' : ContinuousOn Q' (Icc a b) := hQ.continuousOn_derivWithin hu (by simp)
  have hc' : ContinuousOn c' (Icc a b) := hc.1.continuousOn_derivWithin hu (by simp)
  have hf : ContinuousOn (fun t => Q' t (c t)) (Icc a b) := hQ'.clm_apply hc.1.continuousOn
  have hv : ContinuousOn (fun t => Q t (c' t)) (Icc a b) := hQ.continuousOn.clm_apply hc'
  have heval (t : ℝ) (ht : t ∈ Icc a b) :
      derivWithin (fun s => Q s (c t)) (Icc a b) t = Q' t (c t) := by
    have hd := ((hQ.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have he := hd.clm_apply (hasDerivWithinAt_const (x := t) (s := Icc a b) (c := c t))
    simpa only [map_zero, add_zero, zero_add] using he.derivWithin (hu t ht)
  have hproduct : (∫ t in a..b, Q' t (c t) + Q t (c' t)) = 0 := by
    have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun s => Q s (c s)) (Q' t (c t) + Q t (c' t)) t := by
      have hqd := ((hQ.differentiableOn (by simp)) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
      have hcd := ((hc.1.differentiableOn (by simp)) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
      exact (hqd.clm_apply hcd).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hQ.continuousOn.clm_apply hc.1.continuousOn) hd ((hf.add hv).intervalIntegrable_of_Icc (μ := volume) hab.le)
    simpa only [hc.2.1, hc.2.2, map_zero, sub_self] using h
  have hsum := intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc (μ := volume) hab.le) (hv.intervalIntegrable_of_Icc (μ := volume) hab.le)
  have hreplace : (∫ t in a..b, derivWithin (fun s => Q s (c t)) (Icc a b) t) = ∫ t in a..b, Q' t (c t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    exact heval
  rw [hreplace]
  change (∫ t in a..b, Q t (c' t)) = - _
  linarith

/-- The full ORIGINAL first-variation schema, including the printed
integration-by-parts expression. Both equalities are derived natively. -/
theorem firstVariation (U : Set A) (F : A × A → ℝ) (γ c : ℝ → A) (a b : ℝ) :
    firstVariationStatement U F γ c a b := by
  intro hab hU hF hg hc
  refine ⟨firstVariation_raw U F γ c a b hab hU hF hg hc, ?_⟩
  let v := derivWithin γ (Icc a b)
  let dx := fun t => positionCovector F (phase γ a b t)
  let dv := fun t => velocityCovector F (phase γ a b t)
  have hphase := phase_contDiffOn γ a b hab hg.1
  have hm : MapsTo (phase γ a b) (Icc a b) (U ×ˢ (univ : Set A)) := fun _ ht => ⟨hg.2.1 ht, mem_univ _⟩
  obtain ⟨hx, hv⟩ := partial_covectors_contDiffOn U F hU hF
  have hdx : ContDiffOn ℝ ∞ dx (Icc a b) := hx.comp hphase hm
  have hdv : ContDiffOn ℝ ∞ dv (Icc a b) := hv.comp hphase hm
  have hp := actual_covector_integration_by_parts dv c a b hab hdv hc
  have hi0 := (hdx.continuousOn.clm_apply hc.1.continuousOn).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hi1 := (hdv.continuousOn.clm_apply (hc.1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp))).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hi2 : IntervalIntegrable (fun t => derivWithin (fun s => dv s (c t)) (Icc a b) t) volume a b := by
    have hdc := hdv.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
    apply (hdc.clm_apply hc.1.continuousOn).intervalIntegrable_of_Icc (μ := volume) hab.le |>.congr
    intro t ht
    rw [uIoc_of_le hab.le] at ht
    have hd := ((hdv.differentiableOn (by simp)) t (Ioc_subset_Icc_self ht)).hasDerivWithinAt
    have he := hd.clm_apply (hasDerivWithinAt_const (x := t) (s := Icc a b) (c := c t))
    have heq : derivWithin (fun s => dv s (c t)) (Icc a b) t = (derivWithin dv (Icc a b) t) (c t) := by
      simpa only [map_zero, add_zero, zero_add] using he.derivWithin (uniqueDiffOn_Icc hab t (Ioc_subset_Icc_self ht))
    exact heq.symm
  change (∫ t in a..b, dx t (c t) + dv t (derivWithin c (Icc a b) t)) =
    ∫ t in a..b, dx t (c t) - derivWithin (fun s => dv s (c t)) (Icc a b) t
  rw [intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_sub hi0 hi2, hp]
  ring

#print axioms positionCovector_eq_full
#print axioms velocityCovector_eq_full
#print axioms partial_covectors_contDiffOn
#print axioms phase_contDiffOn
#print axioms actual_covector_integration_by_parts
#print axioms firstVariation
end CannasHarness.Variation.Ch19ActualVariationByParts
