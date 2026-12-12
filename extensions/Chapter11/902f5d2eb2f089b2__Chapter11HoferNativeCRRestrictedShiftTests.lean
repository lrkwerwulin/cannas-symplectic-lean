import CannasHarness.Chapter11HoferNativeReflectedCRTrueHessianPlateauEstimate

/-! Actual translations of the restricted product measure and the
genuine weak test identity, with explicit shifted support. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16400000
set_option synthInstance.maxHeartbeats 970000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_product_translation_restrict (S : Set P) (a : P) :
    MeasurePreserving (fun z : P=>z+a) (Measure.restrict ν S)
      (Measure.restrict ν ((fun z=>z+a) '' S)) :=
  (measurePreserving_add_right ν a).restrict_image_emb (Homeomorph.addRight a).measurableEmbedding S

theorem native_hofer_CR_fixed_inner_ball_shift_subset
    (p a : P) (ε δ : ℝ) (h : δ+‖a‖<ε) :
    ball p δ⊆ball p ε ∧ (fun x : P=>x+a) '' ball p δ⊆ball p ε := by
  refine ⟨ball_subset_ball (by linarith [norm_nonneg a]),?_⟩
  rintro y ⟨x,hx,rfl⟩
  have hd : dist (x+a) x=‖a‖ := by
    rw [dist_eq_norm,show x+a-x=a by abel]
  exact mem_ball.mpr ((dist_triangle (x+a) x p).trans_lt (by linarith [mem_ball.mp hx]))

theorem native_hofer_CR_shift_actual_memLp_two_and_square_bound
    {S T : Set P} (a : P) (hST : (fun z : P=>z+a) '' S⊆T) (q : P→W)
    (hq : MemLp q 2 (Measure.restrict ν T)) :
    MemLp (fun z=>q (z+a)) 2 (Measure.restrict ν S) ∧
      (∫ z in S,‖q (z+a)‖^2 ∂ν)≤∫ y in T,‖q y‖^2 ∂ν := by
  let V := (fun z : P=>z+a) '' S
  have hM := Measure.restrict_mono_set ν hST
  have hP := native_hofer_CR_product_translation_restrict S a
  refine ⟨(hq.mono_measure hM).comp_measurePreserving hP,?_⟩
  calc
    _=∫ z in V,‖q z‖^2 ∂ν := hP.integral_comp (Homeomorph.addRight a).measurableEmbedding (fun z=>‖q z‖^2)
    _≤_ := integral_mono_measure hM (ae_of_all _ (fun _=>sq_nonneg _))
      (MemLp.integrable_norm_pow (p:=2) hq (by decide))

private theorem native_hofer_CR_shifted_back_test_fderiv
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (a x e : P) :
    fderiv ℝ (fun y=>φ (y-a)) (x+a) e=fderiv ℝ φ x e := by
  have hArg : HasFDerivAt (fun y : P=>y-a) (ContinuousLinearMap.id ℝ P) (x+a) :=
    (hasFDerivAt_id (x+a)).sub_const a
  have hComp : HasFDerivAt (fun y=>φ (y-a))
      ((fderiv ℝ φ ((x+a)-a)).comp (ContinuousLinearMap.id ℝ P)) (x+a) :=
    ((hφ.differentiable one_ne_zero ((x+a)-a)).hasFDerivAt).comp (x+a) hArg
  rw [hComp.fderiv,ContinuousLinearMap.comp_id,add_sub_cancel_right]

theorem native_hofer_CR_translate_genuine_weak_test
    {S T : Set P} (a : P) (hST : (fun z : P=>z+a) '' S⊆T)
    (q H : P→W) (e : P)
    (hW : ∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆T→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν T) q H ψ e)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆S) :
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν S)
      (fun z=>q (z+a)) (fun z=>H (z+a)) φ e := by
  let V := (fun z : P=>z+a) '' S
  let ψ := fun y : P=>φ (y-a)
  let hP := native_hofer_CR_product_translation_restrict S a
  let hE := (Homeomorph.addRight a).measurableEmbedding
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hSupp : tsupport ψ⊆(fun y=>y-a) ⁻¹' tsupport φ :=
    closure_minimal (fun _ hz=>subset_tsupport φ hz) ((isClosed_tsupport φ).preimage
      (continuous_id.sub continuous_const))
  have hψS : tsupport ψ⊆V := fun z hz=>⟨z-a,hS (hSupp hz),sub_add_cancel z a⟩
  have hWV := native_hofer_CR_weak_test_nested_restriction ν hST q H ψ e hψS
    (hW ψ hψ (hψS.trans hST))
  have hD (z : P) : fderiv ℝ ψ (z+a) e=fderiv ℝ φ z e :=
    native_hofer_CR_shifted_back_test_fderiv φ hφ a z e
  have hI₁ := (hP.integrable_comp_emb hE).mpr hWV.1
  have hI₂ := (hP.integrable_comp_emb hE).mpr hWV.2.1
  refine ⟨?_,?_,?_⟩
  · simpa only [Function.comp_def,ψ,add_sub_cancel_right] using hI₁
  · simpa only [Function.comp_def,hD] using hI₂
  · have hL := hP.integral_comp hE (fun y=>ψ y • H y)
    have hR := hP.integral_comp hE (fun y=>fderiv ℝ ψ y e • q y)
    change (∫ z,φ z • H (z+a) ∂(Measure.restrict ν S))=-(∫ z,fderiv ℝ φ z e • q (z+a) ∂(Measure.restrict ν S))
    have hL' : (∫ z,φ z • H (z+a) ∂(Measure.restrict ν S))=∫ y,ψ y • H y ∂(Measure.restrict ν V) := by
      simpa only [ψ,add_sub_cancel_right] using hL
    have hR' : (∫ z,fderiv ℝ φ z e • q (z+a) ∂(Measure.restrict ν S))=
        ∫ y,fderiv ℝ ψ y e • q y ∂(Measure.restrict ν V) := by
      simpa only [hD] using hR
    exact hL'.trans (hWV.2.2.trans (congrArg Neg.neg hR'.symm))

theorem native_hofer_CR_weak_vector_test_sub_scale
    (μ : Measure P) (q₁ q₀ H₁ H₀ : P→W) (φ : P→ℝ) (e : P) (c : ℝ)
    (h₁ : NativeHoferCRWeakVectorTestIdentity μ q₁ H₁ φ e)
    (h₀ : NativeHoferCRWeakVectorTestIdentity μ q₀ H₀ φ e) :
    NativeHoferCRWeakVectorTestIdentity μ (fun z=>c • (q₁ z-q₀ z)) (fun z=>c • (H₁ z-H₀ z)) φ e := by
  have hL : (fun z=>φ z • (c • (H₁ z-H₀ z)))=
      (fun z=>c • (φ z • H₁ z-φ z • H₀ z)) := by
    funext z
    rw [smul_comm (φ z) c,smul_sub]
  have hR : (fun z=>fderiv ℝ φ z e • (c • (q₁ z-q₀ z)))=
      (fun z=>c • (fderiv ℝ φ z e • q₁ z-fderiv ℝ φ z e • q₀ z)) := by
    funext z
    rw [smul_comm (fderiv ℝ φ z e) c,smul_sub]
  unfold NativeHoferCRWeakVectorTestIdentity
  rw [hL,hR]
  refine ⟨Integrable.smul c (h₁.1.sub h₀.1),Integrable.smul c (h₁.2.1.sub h₀.2.1),?_⟩
  rw [integral_smul,integral_smul,integral_sub h₁.1 h₀.1,integral_sub h₁.2.1 h₀.2.1,h₁.2.2,h₀.2.2,
    smul_sub,smul_sub,smul_neg,smul_neg]
  abel

#print axioms native_hofer_CR_shift_actual_memLp_two_and_square_bound
#print axioms native_hofer_CR_translate_genuine_weak_test
#print axioms native_hofer_CR_weak_vector_test_sub_scale
end CannasHarness.Smooth.Ch11HoferNativeBoundary
