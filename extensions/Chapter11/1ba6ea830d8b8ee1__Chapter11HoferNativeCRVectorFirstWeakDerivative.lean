import CannasHarness.Chapter11HoferNativeCRWeakVectorCoordinates

/-! Genuine first weak derivative of the actual local C¹ curve:
test against the real scalar cutoff, apply first-order Fubini/FTC
to the true globally C¹ product, and use its literal product rule. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15300000
set_option synthInstance.maxHeartbeats 750000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_vector_first_weak_test_rectangle
    (f : P→W) {U : Set P} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (a b c d : ℝ) (hab : a≤b) (hcd : c≤d) (hR : nativeHoferCRClosedRectangle a b c d⊆U)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆Ioo a b×ˢIoo c d)
    (v : P) (hv : v=domainS∨v=domainT) :
    let μ := nativeHoferCRRectMeasure a b c d
    Integrable (fun z=>φ z • (fderiv ℝ f z v)) μ ∧
    Integrable (fun z=>fderiv ℝ φ z v • f z) μ ∧
      (∫ z,φ z • (fderiv ℝ f z v) ∂μ)=-(∫ z,fderiv ℝ φ z v • f z ∂μ) := by
  let R := nativeHoferCRClosedRectangle a b c d
  let μ := nativeHoferCRRectMeasure a b c d
  let w : P→W := fun z=>φ z • f z
  have hφU : tsupport φ⊆U := (hS.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).trans hR
  have hw : ContDiff ℝ 1 w := native_hofer_CR_C1_cutoff_global φ f hU hφ hf hφU
  let D : P→W := fun z=>fderiv ℝ w z v
  have hD : Continuous D := native_hofer_CR_C1_partial_continuous w hw v
  have hiD : Integrable D μ := native_hofer_CR_rectangle_vector_integrable a b c d D hD.continuousOn
  have hFaces := (native_hofer_CR_interior_test_support φ a b c d hS).2
  have hZero : (∫ z,D z ∂μ)=0 := by
    apply native_hofer_CR_weak_target_projection_ext
    intro k
    let ℓ := nativeHoferCRWeakTargetCoordinate k
    let u : P→ℝ := fun z=>ℓ (w z)
    have hu : ContDiff ℝ 1 u := ℓ.contDiff.comp hw
    have hF : NativeHoferCRTestZeroFaces u a b c d :=
      ⟨fun t ht=>by simp only [u,w,hFaces.left t ht,zero_smul,map_zero],
       fun t ht=>by simp only [u,w,hFaces.right t ht,zero_smul,map_zero],
       fun s hs=>by simp only [u,w,hFaces.lower s hs,zero_smul,map_zero],
       fun s hs=>by simp only [u,w,hFaces.upper s hs,zero_smul,map_zero]⟩
    have hZ := native_hofer_CR_C1_rectangle_partial_integral_zero u hu a b c d hab hcd hF v hv
    have he (z : P) : ℓ (D z)=fderiv ℝ u z v := by
      have hh : fderiv ℝ u z=ℓ.comp (fderiv ℝ w z) :=
        (ℓ.hasFDerivAt.comp z (hw.differentiable one_ne_zero z).hasFDerivAt).fderiv
      rw [hh]
      rfl
    change ℓ (∫ z,D z ∂μ)=ℓ 0
    rw [←ℓ.integral_comp_comm hiD,map_zero]
    simp_rw [he]
    exact hZ
  let A : P→W := fun z=>fderiv ℝ φ z v • f z
  let B : P→W := fun z=>φ z • (fderiv ℝ f z v)
  have hA : ContinuousOn A R := (native_hofer_CR_C1_partial_continuous φ hφ v).continuousOn.smul
    (hf.continuousOn.mono hR)
  have hDf : ContinuousOn (fun z=>fderiv ℝ f z v) R :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hR).clm_apply continuousOn_const
  have hB : ContinuousOn B R := hφ.continuous.continuousOn.smul hDf
  have iA : Integrable A μ := native_hofer_CR_rectangle_vector_integrable a b c d A hA
  have iB : Integrable B μ := native_hofer_CR_rectangle_vector_integrable a b c d B hB
  have hEq : D =ᵐ[μ] fun z=>A z+B z := by
    filter_upwards [ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)] with z hz
    have hzU := hR (native_hofer_CR_rectangle_subset_closed a b c d hz)
    have hfz : DifferentiableAt ℝ f z := ((hf z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    change fderiv ℝ (fun z=>φ z • f z) z v=A z+B z
    rw [fderiv_fun_smul (hφ.differentiable one_ne_zero z) hfz]
    simp only [A,B,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,add_comm]
  rw [integral_congr_ae hEq,integral_add iA iB] at hZero
  refine ⟨iB,iA,?_⟩
  change (∫ z,B z ∂μ)=-(∫ z,A z ∂μ)
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact hZero
#print axioms native_hofer_CR_vector_first_weak_test_rectangle
end CannasHarness.Smooth.Ch11HoferNativeBoundary
