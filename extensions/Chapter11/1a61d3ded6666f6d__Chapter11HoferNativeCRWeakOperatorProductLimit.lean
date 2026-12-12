import CannasHarness.Chapter11HoferNativeCRSmoothOperatorWeakProduct

/-! Bounded, eventually exact operator jets pass through genuine
weak tests by Bochner dominated convergence. No hypothesis of
classical differentiability of the vector q is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 640000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_bounded_operator_integral_limit
    (μ : Measure P) (B : ℕ→P→O) (A : P→O) (q : P→W) (hq : Integrable q μ)
    (hB : ∀ n,AEStronglyMeasurable (B n) μ)
    (M : ℝ) (hBnd : ∀ n,∀ᵐ z ∂μ,‖B n z‖≤M)
    (hLim : ∀ᵐ z ∂μ,∀ᶠ n : ℕ in atTop,B n z=A z) :
    Integrable (fun z=>A z (q z)) μ ∧
      Tendsto (fun n=>∫ z,B n z (q z) ∂μ) atTop (𝓝 (∫ z,A z (q z) ∂μ)) := by
  let F : ℕ→P→W := fun n z=>B n z (q z)
  let G : P→W := fun z=>A z (q z)
  have hI (n : ℕ) : Integrable (F n) μ :=
    native_hofer_CR_bounded_operator_integrable_apply μ (B n) q hq (hB n) M (hBnd n)
  have hAe : ∀ᵐ z ∂μ,Tendsto (fun n=>F n z) atTop (𝓝 (G z)) := by
    filter_upwards [hLim] with z hx
    have hEq : (fun n=>F n z)=ᶠ[atTop](fun _=>G z) := hx.mono fun n hn=>congrArg (fun D : O=>D (q z)) hn
    exact tendsto_const_nhds.congr' hEq.symm
  have hM (n : ℕ) : ∀ᵐ z ∂μ,‖F n z‖≤M*‖q z‖ := by
    filter_upwards [hBnd n] with z hz
    exact ((B n z).le_opNorm (q z)).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hMajor : Integrable (fun z=>M*‖q z‖) μ := hq.norm.const_mul M
  have hg : ∀ᵐ z ∂μ,‖G z‖≤M*‖q z‖ := by
    filter_upwards [hLim,ae_all_iff.mpr hM] with z hz hj
    obtain ⟨n,hn⟩ := hz.exists
    have hh := hj n
    change ‖B n z (q z)‖≤_ at hh
    rwa [hn] at hh
  exact ⟨hMajor.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun n=>(hI n).aestronglyMeasurable) hAe) hg,
    tendsto_integral_of_dominated_convergence _ (fun n=>(hI n).aestronglyMeasurable) hMajor hM hAe⟩

private theorem integrable_compact_continuous_scalar_times
    (μ : Measure P) (φ : P→ℝ) (hφ : Continuous φ) (hK : HasCompactSupport φ)
    (q : P→W) (hq : Integrable q μ) :
    Integrable (fun z=>φ z • q z) μ := by
  obtain ⟨K,hB⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  exact hq.bdd_smul (max 0 K) hφ.aestronglyMeasurable (ae_of_all _ (fun z=>by
    by_cases hz : z∈tsupport φ
    · exact (hB z hz).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
      exact le_max_left _ _))

theorem native_hofer_CR_weak_operator_product_limit_on_ball
    (p : P) (ε : ℝ) (B : ℕ→P→O) (A G : P→O) (q H : P→W) (e : P)
    (hB : ∀ n,ContDiffOn ℝ 1 (B n) (ball p ε))
    (M : ℝ) (hBd : ∀ n z,z∈ball p ε→‖B n z‖≤M ∧ ‖fderiv ℝ (B n) z e‖≤M) :
    let μ := Measure.restrict ν (ball p ε)
    (∀ᵐ z ∂μ,∀ᶠ n : ℕ in atTop,B n z=A z ∧ fderiv ℝ (B n) z e=G z)→
    MemLp q 2 μ→MemLp H 2 μ→
    (∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ q H ψ e)→
    ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ (fun z=>A z (q z))
        (fun z=>A z (H z)+G z (q z)) φ e := by
  dsimp only
  intro hA hq hH hWeak φ hφ hS
  let μ := Measure.restrict ν (ball p ε)
  let D := fun n z=>fderiv ℝ (B n) z e
  let dφ := fun z=>fderiv ℝ φ z e
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hK : HasCompactSupport φ :=
    (isCompact_closedBall p ε).of_isClosed_subset (isClosed_tsupport φ) (hS.trans ball_subset_closedBall)
  have hD (n : ℕ) : ContinuousOn (D n) (ball p ε) :=
    ((hB n).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hBmeas (n : ℕ) : AEStronglyMeasurable (B n) μ :=
    (hB n).continuousOn.aestronglyMeasurable measurableSet_ball
  have hDmeas (n : ℕ) : AEStronglyMeasurable (D n) μ :=
    (hD n).aestronglyMeasurable measurableSet_ball
  have hz : ∀ᵐ z ∂μ,z∈ball p ε := ae_restrict_mem measurableSet_ball
  have hBbd (n : ℕ) : ∀ᵐ z ∂μ,‖B n z‖≤M := hz.mono fun z h=> (hBd n z h).1
  have hDbd (n : ℕ) : ∀ᵐ z ∂μ,‖D n z‖≤M := hz.mono fun z h=> (hBd n z h).2
  have hLB : ∀ᵐ z ∂μ,∀ᶠ n in atTop,B n z=A z := hA.mono fun _ h=>h.mono fun _ hn=>hn.1
  have hLD : ∀ᵐ z ∂μ,∀ᶠ n in atTop,D n z=G z := hA.mono fun _ h=>h.mono fun _ hn=>hn.2
  have hR₁ : Integrable (fun z=>φ z • H z) μ :=
    integrable_compact_continuous_scalar_times μ φ hφ.continuous hK H (hH.integrable (by norm_num))
  have hR₂ : Integrable (fun z=>φ z • q z) μ :=
    integrable_compact_continuous_scalar_times μ φ hφ.continuous hK q (hq.integrable (by norm_num))
  have hR₃ : Integrable (fun z=>dφ z • q z) μ :=
    integrable_compact_continuous_scalar_times μ dφ
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hK.fderiv_apply ℝ e)
      q (hq.integrable (by norm_num))
  obtain ⟨hi₁,hl₁⟩ := native_hofer_CR_bounded_operator_integral_limit μ B A _ hR₁ hBmeas M hBbd hLB
  obtain ⟨hi₂,hl₂⟩ := native_hofer_CR_bounded_operator_integral_limit μ D G _ hR₂ hDmeas M hDbd hLD
  obtain ⟨hi₃,hl₃⟩ := native_hofer_CR_bounded_operator_integral_limit μ B A _ hR₃ hBmeas M hBbd hLB
  let S₁ : ℕ→W := fun n=>∫ z,B n z (φ z • H z) ∂μ
  let S₂ : ℕ→W := fun n=>∫ z,D n z (φ z • q z) ∂μ
  let S₃ : ℕ→W := fun n=>∫ z,B n z (dφ z • q z) ∂μ
  have hEq (n : ℕ) : S₁ n+S₂ n=-(S₃ n) := by
    have hT := native_hofer_CR_smooth_operator_weak_product_on_ball p ε (B n) q H e
      (hB n) hq hH hWeak φ hφ hS
    have hI₁ : Integrable (fun z=>B n z (φ z • H z)) μ :=
      native_hofer_CR_bounded_operator_integrable_apply μ (B n) _ hR₁ (hBmeas n) M (hBbd n)
    have hI₂ : Integrable (fun z=>D n z (φ z • q z)) μ :=
      native_hofer_CR_bounded_operator_integrable_apply μ (D n) _ hR₂ (hDmeas n) M (hDbd n)
    have hR := hT.2.2
    change (∫ z,φ z • (B n z (H z)+D n z (q z)) ∂μ)=-(∫ z,dφ z • B n z (q z) ∂μ) at hR
    have ee : (fun z=>φ z • (B n z (H z)+D n z (q z)))=
          fun z=>B n z (φ z • H z)+D n z (φ z • q z) := by
      funext z
      simp only [smul_add,map_smul]
    rw [ee,integral_add hI₁ hI₂] at hR
    simpa only [S₁,S₂,S₃,map_smul] using hR
  have hLim :=
    tendsto_nhds_unique (f:=fun n=>S₁ n+S₂ n) (hl₁.add hl₂)
      (hl₃.neg.congr' (Eventually.of_forall fun n=>(hEq n).symm))
  change Integrable (fun z=>φ z • (A z (H z)+G z (q z))) μ ∧
    Integrable (fun z=>dφ z • A z (q z)) μ ∧ _
  simp only [map_smul] at hi₁ hi₂ hi₃ hLim
  rw [←integral_add hi₁ hi₂] at hLim
  simpa only [smul_add] using ⟨hi₁.add hi₂,hi₃,hLim⟩

#print axioms native_hofer_CR_bounded_operator_integral_limit
#print axioms native_hofer_CR_weak_operator_product_limit_on_ball
end CannasHarness.Smooth.Ch11HoferNativeBoundary
