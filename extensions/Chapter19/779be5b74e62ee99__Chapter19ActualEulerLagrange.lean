import CannasHarness.Chapter19ActualVariationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19ActualEulerLagrange
open Ch19ActualFirstVariation Ch19ActualVariationByParts Ch19ActualEndpointVariation
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Covector time differentiation commutes with actual evaluation at a
FIXED vector, including the original one-sided endpoints. -/
theorem derivWithin_covector_apply_const (Q : ℝ → A →L[ℝ] ℝ) (u : A) (a b t : ℝ)
    (hab : a < b) (hQ : ContDiffOn ℝ ∞ Q (Icc a b)) (ht : t ∈ Icc a b) :
    derivWithin (fun s => Q s u) (Icc a b) t = (derivWithin Q (Icc a b) t) u := by
  have hd := ((hQ.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have he := hd.clm_apply (hasDerivWithinAt_const (x := t) (s := Icc a b) (c := u))
  simpa only [map_zero, add_zero, zero_add] using he.derivWithin (uniqueDiffOn_Icc hab t ht)

/-- Genuine fundamental lemma for continuous covector curves tested
against ALL original smooth endpoint-zero vector curves. Compactly
supported scalar tests and a.e.-to-pointwise passage are proved from
native Mathlib, not supplied as a nondegeneracy witness. -/
theorem covector_zero_of_actual_endpoint_tests (Q : ℝ → A →L[ℝ] ℝ) (a b : ℝ)
    (hQ : ContinuousOn Q (Icc a b))
    (htests : ∀ c : ℝ → A, IsEndpointVariationField c a b → ∫ t in a..b, Q t (c t) = 0) :
    ∀ t ∈ Ioo a b, Q t = 0 := by
  have hdir (u : A) : ∀ t ∈ Ioo a b, Q t u = 0 := by
    let f := fun t : ℝ => Q t u
    have hf : ContinuousOn f (Ioo a b) := (hQ.mono Ioo_subset_Icc_self).clm_apply continuousOn_const
    have hli : LocallyIntegrableOn f (Ioo a b) volume := hf.locallyIntegrableOn measurableSet_Ioo
    have hscalar : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b → ∫ t : ℝ, g t • f t = 0 := by
      intro g hg _hcompact hsupport
      have hga : g a = 0 := by
        by_contra hne
        have h : a ∈ Ioo a b := hsupport (subset_closure (show a ∈ Function.support g from hne))
        exact (lt_irrefl a) h.1
      have hgb : g b = 0 := by
        by_contra hne
        have h : b ∈ Ioo a b := hsupport (subset_closure (show b ∈ Function.support g from hne))
        exact (lt_irrefl b) h.2
      have hc : IsEndpointVariationField (fun t : ℝ => g t • u) a b :=
        ⟨(hg.smul_const u).contDiffOn, by simp [hga], by simp [hgb]⟩
      have hz := htests (fun t : ℝ => g t • u) hc
      have hsup : Function.support (fun t : ℝ => g t * f t) ⊆ Ioc a b := by
        intro t ht
        have hgt : g t ≠ 0 := by
          intro hzero
          exact ht (by simp [hzero])
        have h : t ∈ Ioo a b := hsupport (subset_closure (show t ∈ Function.support g from hgt))
        exact ⟨h.1, h.2.le⟩
      have heq := intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hsup
      simpa only [map_smul, smul_eq_mul, ← heq] using hz
    have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli hscalar
    have hre : f =ᵐ[volume.restrict (Ioo a b)] (fun _ => 0) := (ae_restrict_iff' measurableSet_Ioo).mpr hae
    exact Measure.eqOn_open_of_ae_eq hre isOpen_Ioo hf continuousOn_const
  intro t ht
  ext u
  exact hdir u t ht

/-- Complete original necessary Euler-Lagrange schema for the printed
coordinate action: original minimizing smooth paths imply actual
pointwise E-L, with parameter derivative, integration by parts and the
fundamental lemma all PROVED, not premises. This remains explicitly the
book's coordinate statement until the manifold chart bridge is invoked. -/
theorem minimizingEulerLagrange (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) :
    minimizingEulerLagrangeStatement U F γ a b := by
  intro hab hU hF hg
  let P := fun t => positionCovector F (phase γ a b t)
  let Q := fun t => velocityCovector F (phase γ a b t)
  let D := fun t => P t - derivWithin Q (Icc a b) t
  have hp := phase_contDiffOn γ a b hab hg.1.1
  have hm : MapsTo (phase γ a b) (Icc a b) (U ×ˢ (univ : Set A)) := fun _ ht => ⟨hg.1.2.1 ht, mem_univ _⟩
  obtain ⟨hpx, hpv⟩ := partial_covectors_contDiffOn U F hU hF
  have hP : ContDiffOn ℝ ∞ P (Icc a b) := hpx.comp hp hm
  have hQ : ContDiffOn ℝ ∞ Q (Icc a b) := hpv.comp hp hm
  have hD : ContinuousOn D (Icc a b) := hP.continuousOn.sub (hQ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp))
  have htests : ∀ c : ℝ → A, IsEndpointVariationField c a b → ∫ t in a..b, D t (c t) = 0 := by
    intro c hc
    have hfirst := firstVariation U F γ c a b hab hU hF hg.1 hc
    have hzero := (minimizing_actual_parameter_local_min U F γ c a b hU hg hc).hasDerivAt_eq_zero hfirst.1
    have hibp := hfirst.2.symm.trans hzero
    have heq : (∫ t in a..b, D t (c t)) = ∫ t in a..b, P t (c t) - derivWithin (fun s => Q s (c t)) (Icc a b) t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      intro t ht
      change (P t - derivWithin Q (Icc a b) t) (c t) = P t (c t) - derivWithin (fun s => Q s (c t)) (Icc a b) t
      rw [sub_apply, derivWithin_covector_apply_const Q (c t) a b t hab hQ ht]
    exact heq.trans hibp
  have hzero := covector_zero_of_actual_endpoint_tests D a b hD htests
  intro t ht u
  have hz := congrArg (fun T : A →L[ℝ] ℝ => T u) (hzero t ht)
  change P t u - (derivWithin Q (Icc a b) t) u = 0 at hz
  change P t u = derivWithin (fun s => Q s u) (Icc a b) t
  rw [derivWithin_covector_apply_const Q u a b t hab hQ (Ioo_subset_Icc_self ht)]
  linarith

#print axioms derivWithin_covector_apply_const
#print axioms covector_zero_of_actual_endpoint_tests
#print axioms minimizingEulerLagrange
end CannasHarness.Variation.Ch19ActualEulerLagrange
