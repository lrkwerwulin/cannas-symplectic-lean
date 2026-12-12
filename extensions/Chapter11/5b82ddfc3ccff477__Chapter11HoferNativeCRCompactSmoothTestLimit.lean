import CannasHarness.Chapter11HoferNativeReflectedCRActualL2WeakForcing

/-! Native compact testing via a literal decreasing sequence of
smooth cutoffs, all with support in the original open chart.
No Mathlib distribution-separation module is needed here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

theorem native_hofer_CR_smooth_test_compact_indicator_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure P) (u : P→E) (hu : Integrable u μ)
    {U K : Set P} (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U) :
    ∃ ρ : ℕ→ℝ,StrictAnti ρ ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∃ χ : ℕ→P→ℝ,
        (∀ n,0<ρ n ∧ ContDiff ℝ ∞ (χ n) ∧ tsupport (χ n)⊆U ∧
          support (χ n)=Metric.thickening (ρ n) K ∧ (∀ z∈K,χ n z=1)) ∧
        Tendsto (fun n=>∫ z,χ n z • u z ∂μ) atTop (𝓝 (∫ z in K,u z ∂μ)) := by
  classical
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨ρ,hρ,hρI,hρ₀⟩ := exists_seq_strictAnti_tendsto' hδ
  have hB (n : ℕ) :
      ∃ χ : P→ℝ,ContDiff ℝ ∞ χ ∧ Set.range χ⊆Icc 0 1 ∧
        support χ=Metric.thickening (ρ n) K ∧ (∀ z∈K,χ z=1) := by
    obtain ⟨χ,hC,hRange,hSupport,hOne⟩ :=
      exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ,P)) (n:=(⊤:ℕ∞))
        Metric.isOpen_thickening hK.isClosed (Metric.self_subset_thickening (hρI n).1 K)
    exact ⟨χ,hC.contDiff,hRange,hSupport,fun z hz=>(hOne z).mp hz⟩
  choose χ hχ hRange hSupport hOne using hB
  have hS (n : ℕ) : tsupport (χ n)⊆U := by
    change closure (support (χ n))⊆U
    rw [hSupport]
    have hC : closure (Metric.thickening (ρ n) K)⊆Metric.cthickening (ρ n) K :=
      closure_minimal (Metric.thickening_subset_cthickening (ρ n) K) Metric.isClosed_cthickening
    exact hC.trans ((Metric.cthickening_mono (hρI n).2.le K).trans hδU)
  refine ⟨ρ,hρ,hρ₀,χ,fun n=>⟨(hρI n).1,hχ n,hS n,hSupport n,hOne n⟩,?_⟩
  rw [←integral_indicator hK.measurableSet]
  apply tendsto_integral_of_dominated_convergence (fun z=>‖u z‖)
  · intro n
    exact (hχ n).continuous.aestronglyMeasurable.smul hu.aestronglyMeasurable
  · exact hu.norm
  · intro n
    filter_upwards with z
    have hr := hRange n (Set.mem_range_self z)
    rw [norm_smul,Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  · refine ae_of_all _ (fun z=>?_ )
    by_cases hz : z∈K
    · have hEq : (fun n=>χ n z • u z)=(fun _=>u z) := by
        funext n
        rw [hOne n z hz,one_smul]
      rw [hEq,Set.indicator_of_mem hz]
      exact tendsto_const_nhds
    · rw [Set.indicator_of_notMem hz]
      have hAway : ∃ a>0,z∉Metric.thickening a K := by
        have hm : z∉closure K := by rwa [hK.isClosed.closure_eq]
        rw [Metric.closure_eq_iInter_thickening] at hm
        simp only [mem_iInter,not_forall] at hm
        obtain ⟨a,ha,hza⟩ := hm
        exact ⟨a,ha,hza⟩
      obtain ⟨a,ha,hza⟩ := hAway
      have hEventually : ∀ᶠ n : ℕ in atTop,ρ n<a := (tendsto_order.1 hρ₀).2 a ha
      apply tendsto_const_nhds.congr'
      filter_upwards [hEventually] with n hn
      have hnS : z∉support (χ n) := by
        rw [hSupport]
        exact fun hzN=>hza (Metric.thickening_mono hn.le K hzN)
      rw [notMem_support.mp hnS,zero_smul]

theorem native_hofer_CR_smooth_tests_force_compact_set_integral_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure P) (u : P→E) (hu : Integrable u μ)
    {U : Set P} (hU : IsOpen U)
    (hTest : ∀ φ : P→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆U→(∫ z,φ z • u z ∂μ)=0)
    (K : Set P) (hK : IsCompact K) (hKU : K⊆U) :
    (∫ z in K,u z ∂μ)=0 := by
  obtain ⟨_ρ,_hρ,_hr,χ,hχ,hT⟩ := native_hofer_CR_smooth_test_compact_indicator_limit μ u hu hU hK hKU
  have hZero : (fun n=>∫ z,χ n z • u z ∂μ)=(fun _ : ℕ=>(0:E)) := by
    funext n
    exact hTest (χ n) (hχ n).2.1 (hχ n).2.2.1
  rw [hZero] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

#print axioms native_hofer_CR_smooth_test_compact_indicator_limit
#print axioms native_hofer_CR_smooth_tests_force_compact_set_integral_zero
end CannasHarness.Smooth.Ch11HoferNativeBoundary
