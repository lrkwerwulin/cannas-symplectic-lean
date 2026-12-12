import CannasHarness.Chapter11HoferNativeReflectedCRExplicitVectorWeakTwo

/-! Local test algebra for the true stock-product target. Multiplying
a compactly supported scalar test by a germ of a smooth operator
gives genuine tests, without modifying the underlying weak function. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 320000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal BigOperators
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

def nativeHoferCRWeakTargetAxis (k : Fin 4) : W :=
  ![((1,0),(0,0)),((0,1),(0,0)),((0,0),(1,0)),((0,0),(0,1))] k

theorem native_hofer_CR_weak_target_coordinate_expansion (x : W) :
    (∑ j : Fin 4, nativeHoferCRWeakTargetCoordinate j x • nativeHoferCRWeakTargetAxis j)=x := by
  rw [Fin.sum_univ_four]
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  change ((a*1,a*0),(a*0,a*0)) + ((b*0,b*1),(b*0,b*0)) +
    ((c*0,c*0),(c*1,c*0)) + ((d*0,d*0),(d*0,d*1)) = ((a,b),(c,d))
  simp

theorem native_hofer_CR_weak_apply_matrix_entries (B : O) (x : W) (k : Fin 4) :
    nativeHoferCRWeakTargetCoordinate k (B x)=∑ j : Fin 4,
      nativeHoferCRWeakTargetCoordinate k (B (nativeHoferCRWeakTargetAxis j)) *
        nativeHoferCRWeakTargetCoordinate j x := by
  conv_lhs => rw [←native_hofer_CR_weak_target_coordinate_expansion x]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem native_hofer_CR_scalar_product_test
    (φ b : P→ℝ) {U : Set P} (hU : IsOpen U) (hφ : ContDiff ℝ 1 φ)
    (hb : ContDiffOn ℝ 1 b U) (hs : tsupport φ⊆U) :
    ContDiff ℝ 1 (fun z=>φ z*b z) ∧ tsupport (fun z=>φ z*b z)⊆tsupport φ := by
  refine ⟨?_,tsupport_mul_subset_left⟩
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z∈U
  · exact hφ.contDiffAt.mul ((hb z hz).contDiffAt (hU.mem_nhds hz))
  · have hOpen : (tsupport φ)ᶜ∈𝓝 z := (isClosed_tsupport φ).isOpen_compl.mem_nhds
      (fun h=>hz (hs h))
    have hEq : (fun z=>φ z*b z)=ᶠ[𝓝 z] (fun _ : P=>(0:ℝ)) := by
      filter_upwards [hOpen] with z h
      rw [image_eq_zero_of_notMem_tsupport h,zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : P=>(0:ℝ)) z).congr_of_eventuallyEq hEq

theorem native_hofer_CR_weighted_operator_compact_bound
    (χ : P→ℝ) (B : P→O) {U : Set P} (hU : IsOpen U) (hχ : Continuous χ)
    (hB : ContinuousOn B U) (hs : tsupport χ⊆U) (hc : HasCompactSupport χ) :
    Continuous (fun z=>χ z • B z) ∧ ∃ K≥0,∀ z,‖χ z • B z‖≤K := by
  have hCont : Continuous (fun z=>χ z • B z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z∈U
    · exact hχ.continuousAt.smul ((hB z hz).continuousAt (hU.mem_nhds hz))
    · have hOpen : (tsupport χ)ᶜ∈𝓝 z := (isClosed_tsupport χ).isOpen_compl.mem_nhds
        (fun h=>hz (hs h))
      have hEq : (fun z=>χ z • B z)=ᶠ[𝓝 z] (fun _ : P=>(0:O)) := by
        filter_upwards [hOpen] with z h
        rw [image_eq_zero_of_notMem_tsupport h,zero_smul]
      exact (continuousAt_const : ContinuousAt (fun _ : P=>(0:O)) z).congr_of_eventuallyEq hEq
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn hCont.continuousOn
  refine ⟨hCont,max K 0,le_max_right _ _,fun z=>?_⟩
  by_cases hz : z∈tsupport χ
  · exact (hK z hz).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz,zero_smul,norm_zero]
    exact le_max_right _ _

theorem native_hofer_CR_bounded_operator_integrable_apply
    (μ : Measure P) (B : P→O) (q : P→W) (hq : Integrable q μ)
    (hB : AEStronglyMeasurable B μ) (K : ℝ) (hK : ∀ᵐ z ∂μ,‖B z‖≤K) :
    Integrable (fun z=>B z (q z)) μ := by
  have hC : Continuous (fun p : O×W=>p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hM : AEStronglyMeasurable (fun z=>B z (q z)) μ :=
    hC.comp_aestronglyMeasurable (hB.prodMk hq.aestronglyMeasurable)
  apply (hq.norm.const_mul K).mono' hM
  filter_upwards [hK] with z hz
  exact ((B z).le_opNorm (q z)).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

theorem native_hofer_CR_weighted_operator_integrable_apply
    (μ : Measure P) (χ : P→ℝ) (B : P→O) (q : P→W) (hq : Integrable q μ)
    {U : Set P} (hU : IsOpen U) (hχ : Continuous χ) (hB : ContinuousOn B U)
    (hs : tsupport χ⊆U) (hc : HasCompactSupport χ) :
    Integrable (fun z=>χ z • B z (q z)) μ := by
  obtain ⟨hCont,K,_hK,hBound⟩ := native_hofer_CR_weighted_operator_compact_bound χ B hU hχ hB hs hc
  exact native_hofer_CR_bounded_operator_integrable_apply μ (fun z=>χ z • B z) q hq
    hCont.aestronglyMeasurable K (Eventually.of_forall hBound)

#print axioms native_hofer_CR_weak_apply_matrix_entries
#print axioms native_hofer_CR_scalar_product_test
#print axioms native_hofer_CR_weighted_operator_integrable_apply
end CannasHarness.Smooth.Ch11HoferNativeBoundary
