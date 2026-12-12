import CannasHarness.Chapter11HoferNativeCRDifferenceC1Limit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The C¹ rectangle Jacobian cancellation, with no C² assumption
or mollification oracle. Each finite step has exact product
Lebesgue cancellation; compact interior support gives a common
shift buffer, and the C¹ derivative bound gives a dominated limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13800000
set_option synthInstance.maxHeartbeats 710000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_C1_partial_continuous
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : P→Y) (hu : ContDiff ℝ 1 u) (e : P) :
    Continuous (fun z=>fderiv ℝ u z e) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem native_hofer_CR_difference_zero_outside_buffer
    (u : P→ℝ) {A : Set P} {ε : ℝ} (hε : 0<ε)
    (hK : thickening ε (tsupport u)⊆A) (e : P) (h : ℝ)
    (hShift : ‖h • e‖<ε) {z : P} (hz : z∉A) :
    nativeHoferCRDifferenceQuotient u e h z=0 := by
  have hZ : z∉tsupport u := fun hz'=>
    hz (hK (mem_thickening_iff.mpr ⟨z,hz',by simpa only [dist_self] using hε⟩))
  have hDist : dist z (z+h • e)=‖h • e‖ := by
    rw [dist_comm,dist_eq_norm,show (z+h • e)-z=h • e by abel]
  have hQ : z+h • e∉tsupport u := fun hq=>
    hz (hK (mem_thickening_iff.mpr ⟨z+h • e,hq,hDist.symm ▸ hShift⟩))
  rw [nativeHoferCRDifferenceQuotient,nativeHoferCRTranslatedDifference,
    image_eq_zero_of_notMem_tsupport hZ,image_eq_zero_of_notMem_tsupport hQ,sub_zero,mul_zero]

/-- The actual scalar Jacobian has zero integral on the actual
rectangle for genuine C¹ data with compact interior support.
Only real first derivatives occur in the conclusion or hypotheses. -/
theorem actual_native_hofer_CR_C1_test_jacobian_integral_zero
    (u v : P→ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (a b c d : ℝ) (hU : tsupport u⊆Ioo a b×ˢIoo c d) (hV : tsupport v⊆Ioo a b×ˢIoo c d) :
    nativeHoferCRRectIntegral a b c d (nativeHoferCRTestJacobian u v)=0 := by
  let U := Ioo a b×ˢIoo c d
  let R := nativeHoferCRTestRectangle a b c d
  let μ := nativeHoferCRRectMeasure a b c d
  have hKu : HasCompactSupport u := (native_hofer_CR_interior_test_support u a b c d hU).1
  have hKv : HasCompactSupport v := (native_hofer_CR_interior_test_support v a b c d hV).1
  have hUR : U⊆R := Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
  obtain ⟨ε,hε,hPad⟩ := (show IsCompact (tsupport u) from hKu).exists_thickening_subset_open
    (isOpen_Ioo.prod isOpen_Ioo) hU
  have hBuffer : thickening ε (tsupport u)⊆R := hPad.trans hUR
  let h : ℕ→ℝ := nativeHoferCRPositiveStep ε
  have hStep (n : ℕ) : 0<h n ∧ h n<ε := native_hofer_CR_positive_step_lt hε n
  have hlim : Tendsto h atTop (𝓝 0) := native_hofer_CR_positive_step_tendsto_zero ε
  have hlimNeg : Tendsto (fun n=> -h n) atTop (𝓝 (0:ℝ)) := by simpa only [neg_zero] using hlim.neg
  let A (e e' : P) (n : ℕ) : P→ℝ :=
    fun z=>nativeHoferCRDifferenceQuotient u e (h n) z*nativeHoferCRDifferenceQuotient v e' (-h n) z
  let B (e e' : P) : P→ℝ := fun z=>fderiv ℝ u z e*fderiv ℝ v z e'
  have hS : ‖domainS‖=1 := by simp [domainS]
  have hT : ‖domainT‖=1 := by simp [domainT]
  have hOutside (e e' : P) (he : ‖e‖=1) (n : ℕ) :
      (∫ z,A e e' n z ∂μ)=∫ z,A e e' n z ∂ν := by
    change (∫ z in R,A e e' n z ∂ν)=_
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have ha : ‖h n • e‖<ε := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hStep n).1,he,mul_one]
      exact (hStep n).2
    change nativeHoferCRDifferenceQuotient u e (h n) z*nativeHoferCRDifferenceQuotient v e' (-h n) z=0
    rw [native_hofer_CR_difference_zero_outside_buffer u hε hBuffer e (h n) ha hz,zero_mul]
  have hExact (n : ℕ) : (∫ z,A domainS domainT n z ∂μ)=∫ z,A domainT domainS n z ∂μ := by
    rw [hOutside domainS domainT hS n,hOutside domainT domainS hT n]
    exact native_hofer_CR_integral_difference_quotient_commute u v hu.continuous hv.continuous hKu (h n)
  obtain ⟨M,hM,hDu⟩ := native_hofer_CR_C1_compact_fderiv_bound u hu hKu
  obtain ⟨N,hN,hDv⟩ := native_hofer_CR_C1_compact_fderiv_bound v hv hKv
  have hBd : Integrable (fun _ : P=>M*N) μ := native_hofer_CR_rectangle_integrable a b c d _ continuousOn_const
  have hDom (e e' : P) (he : ‖e‖=1) (he' : ‖e'‖=1) :
      Tendsto (fun n=>∫ z,A e e' n z ∂μ) atTop (𝓝 (∫ z,B e e' z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>M*N) ?_ hBd ?_ ?_
    · intro n
      exact ((native_hofer_CR_difference_quotient_continuous u hu.continuous e (h n)).mul
        (native_hofer_CR_difference_quotient_continuous v hv.continuous e' (-h n))).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun z=>by
        change ‖nativeHoferCRDifferenceQuotient u e (h n) z*nativeHoferCRDifferenceQuotient v e' (-h n) z‖≤M*N
        rw [norm_mul]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) hM
        · have hb := native_hofer_CR_difference_quotient_le_of_fderiv u (hu.differentiable one_ne_zero)
            hM hDu e z (h n)
          simpa only [he,mul_one] using hb
        · have hb := native_hofer_CR_difference_quotient_le_of_fderiv v (hv.differentiable one_ne_zero)
            hN hDv e' z (-h n)
          simpa only [he',mul_one] using hb
    · exact Eventually.of_forall fun z=>
        (native_hofer_CR_difference_quotient_tendsto u e z (hu.differentiable one_ne_zero z)
          h hlim (fun n=>ne_of_gt (hStep n).1)).mul
          (native_hofer_CR_difference_quotient_tendsto v e' z (hv.differentiable one_ne_zero z)
            (fun n=> -h n) hlimNeg (fun n=>neg_ne_zero.mpr (ne_of_gt (hStep n).1)))
  have hEq : (fun n=>∫ z,A domainS domainT n z ∂μ)=(fun n=>∫ z,A domainT domainS n z ∂μ) := funext hExact
  have h1 := hDom domainS domainT hS hT
  rw [hEq] at h1
  have hCross : (∫ z,B domainS domainT z ∂μ)=∫ z,B domainT domainS z ∂μ :=
    tendsto_nhds_unique h1 (hDom domainT domainS hT hS)
  have hInt (e e' : P) : Integrable (B e e') μ := native_hofer_CR_rectangle_integrable a b c d _
    (((native_hofer_CR_C1_partial_continuous u hu e).mul
      (native_hofer_CR_C1_partial_continuous v hv e')).continuousOn)
  change (∫ z,B domainS domainT z-B domainT domainS z ∂μ)=0
  rw [integral_sub (hInt domainS domainT) (hInt domainT domainS),hCross,sub_self]

#print axioms native_hofer_CR_difference_zero_outside_buffer
#print axioms actual_native_hofer_CR_C1_test_jacobian_integral_zero
end CannasHarness.Smooth.Ch11HoferNativeBoundary
