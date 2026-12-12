import CannasHarness.Chapter11HoferNativeCRWeakMixedTestSymmetry

/-! True product Lebesgue restrictions, bounded L² operators,
and a signed residual equality for real compact tests. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

theorem native_hofer_CR_compact_test_integral_nested
    (ν : Measure P) {S R : Set P} (hSR : S⊆R) (φ : P→ℝ) (hS : tsupport φ⊆S)
    (q : P→W) :
    (∫ z,φ z • q z ∂(ν.restrict S))=∫ z,φ z • q z ∂(ν.restrict R) := by
  have h (z : P) (hz : z∉S) : φ z • q z=0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hS h)),zero_smul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz=>h z (fun hzS=>hz (hSR hzS)))).symm

theorem native_hofer_CR_weak_test_nested_restriction
    (ν : Measure P) {S R : Set P} (hSR : S⊆R) (f g : P→W)
    (φ : P→ℝ) (e : P) (hS : tsupport φ⊆S)
    (h : NativeHoferCRWeakVectorTestIdentity (ν.restrict R) f g φ e) :
    NativeHoferCRWeakVectorTestIdentity (ν.restrict S) f g φ e := by
  have hm := Measure.restrict_mono_set ν hSR
  refine ⟨h.1.mono_measure hm,h.2.1.mono_measure hm,?_⟩
  have hD := native_hofer_CR_compact_test_integral_nested ν hSR
    (fun z=>fderiv ℝ φ z e) ((tsupport_fderiv_apply_subset ℝ e).trans hS) f
  exact (native_hofer_CR_compact_test_integral_nested ν hSR φ hS g).trans
    (h.2.2.trans (congrArg Neg.neg hD.symm))

theorem native_hofer_CR_bounded_operator_memLp_two
    (μ : Measure P) (B : P→O) (q : P→W) (hq : MemLp q 2 μ)
    (hB : AEStronglyMeasurable B μ) (K : ℝ) (hK : ∀ᵐ z ∂μ,‖B z‖≤K) :
    MemLp (fun z=>B z (q z)) 2 μ := by
  have hC : Continuous (fun p : O×W=>p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hMeas : AEStronglyMeasurable (fun z=>B z (q z)) μ :=
    hC.comp_aestronglyMeasurable (hB.prodMk hq.aestronglyMeasurable)
  refine (hq.norm.const_mul K).mono' hMeas ?_
  filter_upwards [hK] with z hz
  exact ((B z).le_opNorm (q z)).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

theorem native_hofer_CR_piecewise_partial_bounded_memLp_two
    (ν : Measure P) (p : P) (ε K : ℝ) (L R : P→O)
    (hL : ContDiffOn ℝ 1 L (ball p ε)) (hR : ContDiffOn ℝ 1 R (ball p ε))
    (hJ : ∀ z∈ball p ε,‖fderiv ℝ L z‖≤K ∧ ‖fderiv ℝ R z‖≤K)
    (q : P→W) (hq : MemLp q 2 (ν.restrict (ball p ε))) (e : P) :
    MemLp (fun z=>(nativeHoferCRPiecewisePartial L R e z) (q z)) 2 (ν.restrict (ball p ε)) := by
  classical
  let μ := ν.restrict (ball p ε)
  let G := nativeHoferCRPiecewisePartial L R e
  have hDL : ContinuousOn (fun z=>fderiv ℝ L z e) (ball p ε) :=
    (hL.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hDR : ContinuousOn (fun z=>fderiv ℝ R z e) (ball p ε) :=
    (hR.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hG : AEStronglyMeasurable G μ := by
    let S : Set P := {z | z.1≤0}
    have hS : MeasurableSet S :=
      measurableSet_le (by fun_prop : Measurable (fun z : P=>z.1)) measurable_const
    have hLB : AEStronglyMeasurable (fun z=>fderiv ℝ L z e) μ :=
      hDL.aestronglyMeasurable measurableSet_ball
    have hRB : AEStronglyMeasurable (fun z=>fderiv ℝ R z e) μ :=
      hDR.aestronglyMeasurable measurableSet_ball
    have hP := AEStronglyMeasurable.piecewise hS
      (hLB.mono_measure Measure.restrict_le_self) (hRB.mono_measure Measure.restrict_le_self)
    refine hP.congr (ae_of_all _ (fun z=>?_))
    by_cases hz : z.1≤0
    · simp [G,nativeHoferCRPiecewisePartial,Set.piecewise,S,hz]
    · simp [G,nativeHoferCRPiecewisePartial,Set.piecewise,S,hz]
  apply native_hofer_CR_bounded_operator_memLp_two μ G q hq hG (K*‖e‖)
  filter_upwards [ae_restrict_mem (μ:=ν) measurableSet_ball] with z hz
  change ‖if z.1≤0 then fderiv ℝ L z e else fderiv ℝ R z e‖≤K*‖e‖
  by_cases h : z.1≤0
  · rw [if_pos h]
    exact ((fderiv ℝ L z).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hJ z hz).1 (norm_nonneg _))
  · rw [if_neg h]
    exact ((fderiv ℝ R z).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hJ z hz).2 (norm_nonneg _))

theorem native_hofer_CR_compact_test_memLp_two_integrable
    (μ : Measure P) [IsFiniteMeasure μ] (φ : P→ℝ) (hφ : Continuous φ)
    (hK : HasCompactSupport φ) (F : P→W) (hF : MemLp F 2 μ) :
    Integrable (fun z=>φ z • F z) μ := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  refine (hF.integrable (by norm_num)).bdd_smul (max 0 M) hφ.aestronglyMeasurable (ae_of_all _ (fun z=>?_))
  by_cases hz : z∈tsupport φ
  · exact (hM z hz).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
    exact le_max_left _ _

theorem native_hofer_CR_L2_tested_residual_of_sum
    (μ : Measure P) [IsFiniteMeasure μ] (J V F : P→W)
    (hJ : MemLp J 2 μ) (hV : MemLp V 2 μ) (hF : MemLp F 2 μ)
    (φ : P→ℝ) (hφ : Continuous φ) (hK : HasCompactSupport φ)
    (h : (∫ z,φ z • J z ∂μ)=∫ z,φ z • (V z+F z) ∂μ) :
    Integrable (fun z=>φ z • (J z-V z)) μ ∧
    Integrable (fun z=>φ z • F z) μ ∧
    (∫ z,φ z • (J z-V z) ∂μ)=∫ z,φ z • F z ∂μ := by
  have hJi := native_hofer_CR_compact_test_memLp_two_integrable μ φ hφ hK J hJ
  have hVi := native_hofer_CR_compact_test_memLp_two_integrable μ φ hφ hK V hV
  have hFi := native_hofer_CR_compact_test_memLp_two_integrable μ φ hφ hK F hF
  simp only [smul_add,integral_add hVi hFi] at h
  simp only [smul_sub,integral_sub hJi hVi]
  exact ⟨hJi.sub hVi,hFi,sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))⟩

#print axioms native_hofer_CR_weak_test_nested_restriction
#print axioms native_hofer_CR_piecewise_partial_bounded_memLp_two
#print axioms native_hofer_CR_L2_tested_residual_of_sum
end CannasHarness.Smooth.Ch11HoferNativeBoundary
