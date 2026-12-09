import CannasHarness.CodexAIGCUnnumbered30TransitionJacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Change of variables on actual Delzant chart overlaps

The atlas transition maps restricted product Lebesgue volume on its
actual open source to restricted product Lebesgue volume on its target.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set Filter MeasureTheory
open scoped ContDiff

/-- A differentiable real chart transition with unit absolute Jacobian
preserves any Haar volume restricted to its open source and target. -/
theorem ch30OpenPartialHomeomorph_map_restrict_of_abs_det_eq_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (t : OpenPartialHomeomorph E E)
    (hD : DifferentiableOn ℝ t t.source)
    (hdet : ∀ z ∈ t.source, |LinearMap.det (fderiv ℝ t z).toLinearMap| = 1) :
    Measure.map t (μ.restrict t.source) = μ.restrict t.target := by
  classical
  have hs := t.open_source.measurableSet
  have hmc := t.continuousOn.aemeasurable (μ := μ) hs
  ext s hsm
  rw [Measure.map_apply_of_aemeasurable hmc hsm, Measure.restrict_apply' hs,
    Measure.restrict_apply hsm]
  let R := t ⁻¹' s ∩ t.source
  have hRm : MeasurableSet R := by
    let T : E → E := t.source.piecewise t 0
    have hT : Measurable T := t.continuousOn.measurable_piecewise continuous_zero.continuousOn hs
    have he : R = T ⁻¹' s ∩ t.source := by
      ext x
      by_cases hx : x ∈ t.source
      · simp [R,T,hx]
      · simp [R,T,hx]
    rw [he]
    exact (hT hsm).inter hs
  have he : t '' R = s ∩ t.target := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx,hxs⟩, rfl⟩
      exact ⟨hx,t.map_source hxs⟩
    · rintro ⟨hys,hyt⟩
      refine ⟨t.symm y, ⟨?_,t.map_target hyt⟩, t.right_inv hyt⟩
      change t (t.symm y) ∈ s
      rw [t.right_inv hyt]
      exact hys
  have hF (z : E) (hz : z ∈ R) : HasFDerivWithinAt t (fderiv ℝ t z) R z :=
    ((hD z hz.2).differentiableAt (t.open_source.mem_nhds hz.2)).hasFDerivAt.hasFDerivWithinAt
  have hcov := lintegral_abs_det_fderiv_eq_addHaar_image μ hRm hF (t.injOn.mono fun _ h ↦ h.2)
  have hconst : (fun z ↦ ENNReal.ofReal |LinearMap.det (fderiv ℝ t z).toLinearMap|) =ᵐ[μ.restrict R]
      (fun _ ↦ (1 : ENNReal)) := by
    filter_upwards [ae_restrict_mem hRm] with z hz
    change ENNReal.ofReal |LinearMap.det (fderiv ℝ t z).toLinearMap| = 1
    rw [hdet z hz.2, ENNReal.ofReal_one]
  have h₁ : (∫⁻ z in R, ENNReal.ofReal |LinearMap.det (fderiv ℝ t z).toLinearMap| ∂μ) =
      μ R := by
    rw [lintegral_congr_ae hconst, lintegral_one, Measure.restrict_apply_univ]
  change μ R = μ (s ∩ t.target)
  rw [← h₁, hcov, he]

variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

/-- Exact equality of restricted coordinate Lebesgue volumes for each
transition of the actual Delzant atlas. -/
theorem ch30VertexPartialTransition_map_volume_restrict
    (c e : Ch29VertexChartData v bounds) :
    let t := (ch29VertexPartialHomeomorph c).symm.trans (ch29VertexPartialHomeomorph e)
    Measure.map t ((volume : Measure (Fin n → ℂ)).restrict t.source) =
      volume.restrict t.target :=
  ch30OpenPartialHomeomorph_map_restrict_of_abs_det_eq_one volume _
    ((ch29VertexPartialTransitions_smooth c e).differentiableOn (by simp))
    (fun w hw ↦ ch30VertexPartialTransition_abs_det_fderiv_eq_one c e w hw)

#print axioms ch30OpenPartialHomeomorph_map_restrict_of_abs_det_eq_one
#print axioms ch30VertexPartialTransition_map_volume_restrict

end CannasHarness.Delzant
