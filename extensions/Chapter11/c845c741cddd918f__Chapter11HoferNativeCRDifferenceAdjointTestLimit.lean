import CannasHarness.Chapter11HoferNativeReflectedCRWeakTangentialCutoffEnergy

/-! Put the true finite difference on the genuine test using
restricted measure translation. The sign and supports are exact,
and dominated convergence uses only the original L² field. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRAdjointDifferenceTest (φ : P→ℝ) (e : P) (h : ℝ) (z : P) : ℝ :=
  h⁻¹*(φ (z-h • e)-φ z)

theorem native_hofer_CR_adjoint_test_is_negative_backward_difference
    (φ : P→ℝ) (e : P) (h : ℝ) (z : P) :
    nativeHoferCRAdjointDifferenceTest φ e h z= -nativeHoferCRDifferenceQuotient φ e (-h) z := by
  simp only [nativeHoferCRAdjointDifferenceTest,nativeHoferCRDifferenceQuotient,
    nativeHoferCRTranslatedDifference,inv_neg,neg_mul,neg_neg,neg_smul,sub_eq_add_neg]

theorem native_hofer_CR_exact_weak_jet_difference_adjoint_test
    (p : P) (ε : ℝ) {S : Set P} (hS : S⊆ball p ε)
    (φ : P→ℝ) (hφ : Continuous φ) (hφS : tsupport φ⊆S)
    (u : P→W) (hu : MemLp u 2 (Measure.restrict ν (ball p ε))) (e : P) (h : ℝ)
    (hshift : (fun z : P=>z+h • e) '' S⊆ball p ε) :
    (∫ z in S,φ z • nativeHoferCRVectorDifference u e h z ∂ν)=
      ∫ z in ball p ε,nativeHoferCRAdjointDifferenceTest φ e h z • u z ∂ν := by
  let T := ball p ε
  let μ := Measure.restrict ν T
  let μS := Measure.restrict ν S
  let a := h • e
  let V := (fun z : P=>z+a) '' S
  let ψ := fun z=>φ (z-a)
  let hP := native_hofer_CR_product_translation_restrict S a
  let hEmb := (Homeomorph.addRight a).measurableEmbedding
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hψ : Continuous ψ := hφ.comp (continuous_id.sub continuous_const)
  have hPre : tsupport ψ⊆(fun z=>z-a) ⁻¹' tsupport φ :=
    closure_minimal (fun _ hz=>subset_tsupport φ hz) ((isClosed_tsupport φ).preimage
      (continuous_id.sub continuous_const))
  have hψV : tsupport ψ⊆V := fun z hz=>⟨z-a,hφS (hPre hz),sub_add_cancel z a⟩
  have hφK : HasCompactSupport φ := (isCompact_closedBall p ε).of_isClosed_subset
    (isClosed_tsupport _) ((hφS.trans hS).trans ball_subset_closedBall)
  have hψK : HasCompactSupport ψ := (isCompact_closedBall p ε).of_isClosed_subset
    (isClosed_tsupport _) ((hψV.trans hshift).trans ball_subset_closedBall)
  have hi₀ : Integrable (fun z=>φ z • u z) μ :=
    native_hofer_CR_compact_test_memLp_two_integrable μ φ hφ hφK u hu
  have hi₁ : Integrable (fun z=>ψ z • u z) μ :=
    native_hofer_CR_compact_test_memLp_two_integrable μ ψ hψ hψK u hu
  have hi₀' : Integrable (fun z=>φ z • u z) μS := hi₀.mono_measure (Measure.restrict_mono_set ν hS)
  have hi₁' : Integrable (fun z=>φ z • u (z+a)) μS := by
    have hx := (hP.integrable_comp_emb hEmb).mpr (hi₁.mono_measure (Measure.restrict_mono_set ν hshift))
    simpa only [Function.comp_def,ψ,add_sub_cancel_right] using hx
  have he₀ := native_hofer_CR_compact_test_integral_nested ν hS φ hφS u
  have he₁ : (∫ z,φ z • u (z+a) ∂μS)=∫ z,ψ z • u z ∂μ := by
    have hX := hP.integral_comp hEmb (fun z=>ψ z • u z)
    have hV : (∫ z,φ z • u (z+a) ∂μS)=∫ z,ψ z • u z ∂(Measure.restrict ν V) := by
      simpa only [ψ,add_sub_cancel_right] using hX
    exact hV.trans (native_hofer_CR_compact_test_integral_nested ν hshift ψ hψV u)
  have hL : (fun z=>φ z • nativeHoferCRVectorDifference u e h z)=
      fun z=>h⁻¹ • (φ z • u (z+a)-φ z • u z) := by
    funext z
    change φ z • (h⁻¹ • (u (z+a)-u z))=_
    rw [smul_comm,smul_sub]
  have hR : (fun z=>nativeHoferCRAdjointDifferenceTest φ e h z • u z)=
      fun z=>h⁻¹ • (ψ z • u z-φ z • u z) := by
    funext z
    change (h⁻¹*(ψ z-φ z)) • u z=_
    rw [mul_smul,sub_smul]
  change (∫ z,φ z • nativeHoferCRVectorDifference u e h z ∂μS)=
    ∫ z,nativeHoferCRAdjointDifferenceTest φ e h z • u z ∂μ
  rw [hL,hR,integral_smul,integral_smul,integral_sub hi₁' hi₀',integral_sub hi₁ hi₀,he₁,he₀]

theorem native_hofer_CR_adjoint_weak_tangential_pairing_limit
    (p : P) (ε : ℝ) {S : Set P} (hS : S⊆ball p ε)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hφS : tsupport φ⊆S)
    (u : P→W) (hu : MemLp u 2 (Measure.restrict ν (ball p ε)))
    (e : P) (h : ℕ→ℝ) (hlim : Tendsto h atTop (𝓝 0)) (hne : ∀ n,h n≠0)
    (hshift : ∀ n,(fun z : P=>z+h n • e) '' S⊆ball p ε) :
    Tendsto (fun n=>∫ z in S,φ z • nativeHoferCRVectorDifference u e (h n) z ∂ν) atTop
      (𝓝 (-(∫ z in S,fderiv ℝ φ z e • u z ∂ν))) := by
  let μ := Measure.restrict ν (ball p ε)
  let R := fun n z=>nativeHoferCRAdjointDifferenceTest φ e (h n) z • u z
  let l := fun z=> -(fderiv ℝ φ z e) • u z
  have hK : HasCompactSupport φ := (isCompact_closedBall p ε).of_isClosed_subset
    (isClosed_tsupport _) ((hφS.trans hS).trans ball_subset_closedBall)
  obtain ⟨M,hM,hd⟩ := native_hofer_CR_C1_compact_fderiv_bound φ hφ hK
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hT : Tendsto (fun n=>∫ z,R n z ∂μ) atTop (𝓝 (∫ z,l z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z=>M*‖e‖*‖u z‖) ?_ ?_ ?_ ?_
    · intro n
      have hc : Continuous (nativeHoferCRAdjointDifferenceTest φ e (h n)) :=
        continuous_const.mul ((hφ.continuous.comp (continuous_id.sub continuous_const)).sub hφ.continuous)
      exact hc.aestronglyMeasurable.smul hu.aestronglyMeasurable
    · exact (hu.integrable (by norm_num)).norm.const_mul _
    · intro n
      apply ae_of_all
      intro z
      change ‖nativeHoferCRAdjointDifferenceTest φ e (h n) z • u z‖≤_
      rw [norm_smul,native_hofer_CR_adjoint_test_is_negative_backward_difference,norm_neg]
      exact mul_le_mul_of_nonneg_right
        (native_hofer_CR_difference_quotient_le_of_fderiv φ (hφ.differentiable one_ne_zero) hM hd e z (-h n))
        (norm_nonneg _)
    · apply ae_of_all
      intro z
      have hneg : Tendsto (fun n=> -h n) atTop (𝓝 (0:ℝ)) := by simpa only [neg_zero] using hlim.neg
      have hD := native_hofer_CR_difference_quotient_tendsto φ e z (hφ.differentiable one_ne_zero z)
        (fun n=> -h n) hneg (fun n=>neg_ne_zero.mpr (hne n))
      have hw := hD.neg.smul (tendsto_const_nhds (x:=u z))
      simpa only [R,l,native_hofer_CR_adjoint_test_is_negative_backward_difference] using hw
  have hlimEq : (∫ z,l z ∂μ)= -(∫ z in S,fderiv ℝ φ z e • u z ∂ν) := by
    have hR := native_hofer_CR_compact_test_integral_nested ν hS (fun z=>fderiv ℝ φ z e)
      ((tsupport_fderiv_apply_subset ℝ e).trans hφS) u
    have hF : l=fun z=> -(fderiv ℝ φ z e • u z) := funext (fun _=>neg_smul _ _)
    rw [hF,integral_neg,hR]
  rw [hlimEq] at hT
  exact hT.congr (fun n=>(native_hofer_CR_exact_weak_jet_difference_adjoint_test p ε hS φ
    hφ.continuous hφS u hu e (h n) (hshift n)).symm)

#print axioms native_hofer_CR_adjoint_test_is_negative_backward_difference
#print axioms native_hofer_CR_exact_weak_jet_difference_adjoint_test
#print axioms native_hofer_CR_adjoint_weak_tangential_pairing_limit
end CannasHarness.Smooth.Ch11HoferNativeBoundary
