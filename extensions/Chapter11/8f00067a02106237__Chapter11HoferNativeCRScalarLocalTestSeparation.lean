import CannasHarness.Chapter11HoferNativeCRCompactSmoothTestLimit

/-! A genuinely measurable scalar representative is detected by
the actual compact tests. Apply inner regularity to the positive
region, obtain a positive compact set there, and use the positive
support theorem for its integral. Repeat with the negative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 680000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

private theorem native_hofer_CR_positive_compacts_detect_nonpositivity
    (μ : Measure P) [Measure.InnerRegular μ] (u : P→ℝ) (hu : Integrable u μ)
    {U : Set P} (hU : IsOpen U) (hAEU : ∀ᵐ z ∂μ,z∈U)
    (hK : ∀ K : Set P,IsCompact K→K⊆U→(∫ z in K,u z ∂μ)=0) :
    ∀ᵐ z ∂μ,u z≤0 := by
  let g := hu.aestronglyMeasurable.mk u
  have hm : Measurable g := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hug : u=ᵐ[μ] g := hu.aestronglyMeasurable.ae_eq_mk
  have hg : Integrable g μ := hu.congr hug
  let S := U∩{z : P | 0<g z}
  have hS : MeasurableSet S := hU.measurableSet.inter (measurableSet_lt measurable_const hm)
  have hNull : μ S=0 := by
    by_contra h
    obtain ⟨K,hKS,hC,hμK⟩ := hS.exists_lt_isCompact (μ:=μ) (pos_iff_ne_zero.mpr h)
    let μK := μ.restrict K
    have hKSupp : K⊆support g := fun z hz=>ne_of_gt (hKS hz).2
    have hPosMass : 0<μK (support g) := by
      change 0<μ.restrict K (support g)
      rw [Measure.restrict_apply (measurableSet_support hm),Set.inter_eq_right.mpr hKSupp]
      exact hμK
    have hNonneg : 0≤ᵐ[μK] g := (ae_restrict_mem hC.measurableSet).mono (fun z hz=>(hKS hz).2.le)
    have hPosInt : 0<∫ z,g z ∂μK :=
      (integral_pos_iff_support_of_nonneg_ae hNonneg (hg.mono_measure Measure.restrict_le_self)).mpr hPosMass
    have hEq : (∫ z,g z ∂μK)=(∫ z in K,u z ∂μ) :=
      integral_congr_ae (hug.symm.filter_mono (ae_mono Measure.restrict_le_self))
    exact hPosInt.ne' (hEq.trans (hK K hC (hKS.trans inter_subset_left)))
  have hs : ∀ᵐ z ∂μ,z∉S := by
    rw [ae_iff]
    simpa using hNull
  filter_upwards [hAEU,hs,hug] with z hz hzS hzEq
  rw [hzEq]
  exact le_of_not_gt (fun hp=>hzS ⟨hz,hp⟩)

theorem native_hofer_CR_scalar_compact_integrals_detect_ae_zero
    (μ : Measure P) [Measure.InnerRegular μ] (u : P→ℝ) (hu : Integrable u μ)
    {U : Set P} (hU : IsOpen U) (hAEU : ∀ᵐ z ∂μ,z∈U)
    (hK : ∀ K : Set P,IsCompact K→K⊆U→(∫ z in K,u z ∂μ)=0) :
    u=ᵐ[μ] (fun _=>0) := by
  have hPlus := native_hofer_CR_positive_compacts_detect_nonpositivity μ u hu hU hAEU hK
  have hneg (K : Set P) (hc : IsCompact K) (hKU : K⊆U) : (∫ z in K,-u z ∂μ)=0 := by
    rw [integral_neg,hK K hc hKU,neg_zero]
  have hMinus := native_hofer_CR_positive_compacts_detect_nonpositivity μ (fun z=>-u z)
    hu.neg hU hAEU hneg
  filter_upwards [hPlus,hMinus] with z h₁ h₂
  exact le_antisymm h₁ (neg_nonpos.mp h₂)

/-- Actual quantitative or positivity arguments are not assumed:
Smooth test annihilation on the genuine restricted product measure
already detects the a.e. scalar representative. -/
theorem native_hofer_CR_same_ball_scalar_smooth_tests_detect_ae_zero
    (p : P) (ε : ℝ) (u : P→ℝ) :
    let μ := Measure.restrict ν (ball p ε)
    Integrable u μ→
    (∀ φ : P→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball p ε→(∫ z,φ z*u z ∂μ)=0)→
    u=ᵐ[μ] (fun _=>0) := by
  dsimp only
  intro hu hTest
  let μ := Measure.restrict ν (ball p ε)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  haveI : Measure.InnerRegular μ := inferInstance
  apply native_hofer_CR_scalar_compact_integrals_detect_ae_zero μ u hu
    isOpen_ball (ae_restrict_mem measurableSet_ball)
  apply native_hofer_CR_smooth_tests_force_compact_set_integral_zero μ u hu isOpen_ball
  intro φ hφ hS
  simpa only [smul_eq_mul] using hTest φ hφ hS

theorem native_hofer_CR_same_ball_scalar_C2_tests_detect_ae_zero
    (p : P) (ε : ℝ) (u : P→ℝ) :
    let μ := Measure.restrict ν (ball p ε)
    Integrable u μ→
    (∀ φ : P→ℝ,ContDiff ℝ 2 φ→tsupport φ⊆ball p ε→(∫ z,φ z*u z ∂μ)=0)→
    u=ᵐ[μ] (fun _=>0) := by
  dsimp only
  intro hI hT
  have hc : (2:ℕ∞ω)≤(∞:ℕ∞ω) := WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top)
  exact native_hofer_CR_same_ball_scalar_smooth_tests_detect_ae_zero p ε u hI
    (fun φ hφ hS=>hT φ (hφ.of_le hc) hS)

#print axioms native_hofer_CR_scalar_compact_integrals_detect_ae_zero
#print axioms native_hofer_CR_same_ball_scalar_smooth_tests_detect_ae_zero
#print axioms native_hofer_CR_same_ball_scalar_C2_tests_detect_ae_zero
end CannasHarness.Smooth.Ch11HoferNativeBoundary
