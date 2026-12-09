import CannasHarness.CodexAIGCChapter30NativeCartanSphereShrinkingLimit

/-! Exact angular/radial Bochner formula for arbitrary integrable
functions on the actual signed block model, not just radial functions. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Metric Set Filter MeasureTheory Module
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary

namespace CannasHarness.Smooth.NativeCartanExcision

variable {m : ℕ}

theorem sphereRadial_polarInverse (q : Sphere m) (r : Ioi (0 : ℝ)) :
    ((homeomorphUnitSphereProd (Model (m+1))).symm (q,r)).val = sphereRadial r.val q := rfl

/-- The literal product measure is the accepted actual sphere measure
and the genuine radial Lebesgue factor r^(2m+1). This interface keeps
the weighted radial measure until the next ordinary integral step. -/
theorem sphereRadial_integrable_prod (f : Model (m+1) → ℝ) (hf : Integrable f) :
    Integrable (fun z : Sphere m × Ioi (0 : ℝ) => f (sphereRadial z.2.val z.1))
      ((sphereArea m).prod (Measure.volumeIoiPow (m*2+1))) := by
  let E := Model (m+1)
  let e := homeomorphUnitSphereProd E
  let i : ({(0:E)}ᶜ : Set E) → E := Subtype.val
  have hd : finrank ℝ E - 1 = m*2+1 := by
    rw [model_finrank]
    omega
  have H := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [hd] at H
  have he := H.symm e.toMeasurableEquiv
  have hfI := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:E)).compl).mp
    (hf.integrableOn (s := ({(0:E)}ᶜ : Set E)))
  change Integrable (f ∘ i ∘ e.symm) _
  exact (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hfI

theorem sphereRadial_integral_prod (f : Model (m+1) → ℝ) :
    (∫ z : Model (m+1), f z) =
      ∫ z : Sphere m × Ioi (0 : ℝ), f (sphereRadial z.2.val z.1)
        ∂(sphereArea m).prod (Measure.volumeIoiPow (m*2+1)) := by
  let E := Model (m+1)
  let e := homeomorphUnitSphereProd E
  let i : ({(0:E)}ᶜ : Set E) → E := Subtype.val
  have hd : finrank ℝ E - 1 = m*2+1 := by
    rw [model_finrank]
    omega
  have H := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [hd] at H
  have he := H.symm e.toMeasurableEquiv
  calc
    _ = ∫ z : ({(0:E)}ᶜ : Set E), f (i z) ∂(volume : Measure E).comap i := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = _ := by
      symm
      exact he.integral_comp e.symm.measurableEmbedding (f ∘ i)

/-- Ordinary real radial parameter, genuine ordinary sphere measure,
and the exact Lebesgue factor, in the order required for annular
cutoff/primitive integration. -/
theorem sphereRadial_integral_iterated (f : Model (m+1) → ℝ) (hf : Integrable f) :
    (∫ z : Model (m+1), f z) =
      ∫ r in Ioi (0 : ℝ), r^(m*2+1) * ∫ q : Sphere m, f (sphereRadial r q) ∂sphereArea m := by
  rw [sphereRadial_integral_prod f]
  have hI := sphereRadial_integrable_prod f hf
  haveI : IsFiniteMeasure (sphereArea m) := by unfold sphereArea; infer_instance
  rw [integral_prod_symm _ hI]
  let g : ℝ → ℝ := fun r => ∫ q : Sphere m, f (sphereRadial r q) ∂sphereArea m
  change (∫ r : Ioi (0 : ℝ), g r.val ∂Measure.volumeIoiPow (m*2+1)) = _
  rw [Measure.volumeIoiPow,integral_withDensity_eq_integral_toReal_smul]
  · calc
      _ = ∫ r : Ioi (0 : ℝ), r.val^(m*2+1) * g r.val ∂volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
        apply integral_congr_ae
        filter_upwards with r
        rw [ENNReal.toReal_ofReal (pow_nonneg r.property.le _),smul_eq_mul]
      _ = _ := integral_subtype_comap (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi)
        (fun r : ℝ => r^(m*2+1) * g r)
  · exact ENNReal.continuous_ofReal.measurable.comp (measurable_subtype_coe.pow_const _)
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

end CannasHarness.Smooth.NativeCartanExcision
