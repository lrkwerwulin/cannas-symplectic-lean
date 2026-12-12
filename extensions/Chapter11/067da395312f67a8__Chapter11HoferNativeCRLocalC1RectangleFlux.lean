import CannasHarness.Chapter11HoferNativeReflectedCRExplicitVectorWeakTwo

/-! Bochner flux through the two coordinate faces of a genuine
rectangle for a C¹ branch defined on an open neighborhood.
This is the local operator-valued Fubini–FTC needed at the seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 760000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_local_C1_normal_rectangle_flux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : P→E) {U : Set P} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (a b c d : ℝ) (hab : a≤b) (hR : nativeHoferCRClosedRectangle a b c d⊆U) :
    (∫ z,fderiv ℝ u z domainS ∂nativeHoferCRRectMeasure a b c d)=
      ∫ t in Ioc c d,u (b,t)-u (a,t) := by
  let Q := nativeHoferCRClosedRectangle a b c d
  let D : P→E := fun z=>fderiv ℝ u z domainS
  have hD : ContinuousOn D Q :=
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hR).clm_apply continuousOn_const
  have hi : IntegrableOn D (Ioc a b×ˢIoc c d) ν :=
    native_hofer_CR_rectangle_vector_integrable a b c d D hD
  have hiSw : Integrable (Function.uncurry (fun s t=>D (s,t)))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact hi
  change (∫ z in Ioc a b×ˢIoc c d,D z ∂ν)=_
  rw [setIntegral_prod D hi,integral_integral_swap hiSw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htc : t∈Icc c d := Ioc_subset_Icc_self ht
  rw [←intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    have hz := hR (show (s,t)∈Q from ⟨(uIcc_of_le hab) ▸ hs,htc⟩)
    have hUder : DifferentiableAt ℝ u (s,t) :=
      ((hu (s,t) hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    have h := hUder.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    simpa only [D,domainS,Function.comp_def,id_eq] using h
  · have hc : ContinuousOn (fun s : ℝ=>D (s,t)) (Icc a b) :=
      hD.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hs=>⟨hs,htc⟩)
    exact hc.intervalIntegrable_of_Icc hab

theorem native_hofer_CR_local_C1_tangent_rectangle_flux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : P→E) {U : Set P} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (a b c d : ℝ) (hcd : c≤d) (hR : nativeHoferCRClosedRectangle a b c d⊆U) :
    (∫ z,fderiv ℝ u z domainT ∂nativeHoferCRRectMeasure a b c d)=
      ∫ s in Ioc a b,u (s,d)-u (s,c) := by
  let Q := nativeHoferCRClosedRectangle a b c d
  let D : P→E := fun z=>fderiv ℝ u z domainT
  have hD : ContinuousOn D Q :=
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hR).clm_apply continuousOn_const
  have hi : IntegrableOn D (Ioc a b×ˢIoc c d) ν :=
    native_hofer_CR_rectangle_vector_integrable a b c d D hD
  change (∫ z in Ioc a b×ˢIoc c d,D z ∂ν)=_
  rw [setIntegral_prod D hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsc : s∈Icc a b := Ioc_subset_Icc_self hs
  rw [←intervalIntegral.integral_of_le hcd]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have hz := hR (show (s,t)∈Q from ⟨hsc,(uIcc_of_le hcd) ▸ ht⟩)
    have hUder : DifferentiableAt ℝ u (s,t) :=
      ((hu (s,t) hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    have h := hUder.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    simpa only [D,domainT,Function.comp_def] using h
  · have hc : ContinuousOn (fun t : ℝ=>D (s,t)) (Icc c d) :=
      hD.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht=>⟨hsc,ht⟩)
    exact hc.intervalIntegrable_of_Icc hcd
#print axioms native_hofer_CR_local_C1_normal_rectangle_flux
#print axioms native_hofer_CR_local_C1_tangent_rectangle_flux
end CannasHarness.Smooth.Ch11HoferNativeBoundary
