import CannasHarness.Chapter11HoferNativeBishopFrozenCREnergyIdentity

/-! Genuine interior L² absorption for any fixed complex operator.
The threshold depends on the norm comparison for that actual
operator and basis; it is not the threshold for standard J. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

def nativeBishopCRFrozenEpsilon (B : Module.Basis ι ℝ F) (K : F→L[ℝ]F) : ℝ :=
  1/(2*Real.sqrt (nativeBishopCRMetricLower B*nativeBishopCRMetricUpper B K))

theorem native_bishop_frozen_CR_perturbation_threshold (B : Module.Basis ι ℝ F) (K : F→L[ℝ]F) :
    0<nativeBishopCRFrozenEpsilon B K ∧
      2*nativeBishopCRMetricUpper B K*nativeBishopCRMetricLower B*(nativeBishopCRFrozenEpsilon B K)^2=1/2 := by
  have h := native_bishop_CR_frozen_metric_positive_constants B K
  let x := nativeBishopCRMetricLower B*nativeBishopCRMetricUpper B K
  have hx : 0<x := mul_pos h.1 h.2
  have hs : 0<Real.sqrt x := Real.sqrt_pos.2 hx
  refine ⟨div_pos one_pos (mul_pos (by norm_num) hs),?_⟩
  unfold nativeBishopCRFrozenEpsilon
  rw [show 2*nativeBishopCRMetricUpper B K*nativeBishopCRMetricLower B=2*x by dsimp [x]; ring]
  change 2*x*(1/(2*Real.sqrt x))^2=1/2
  rw [div_pow,mul_pow,Real.sq_sqrt hx.le]
  field_simp

theorem native_bishop_frozen_CR_pointwise_perturbation
    (B : Module.Basis ι ℝ F) (K C : F→L[ℝ]F) (p q : F)
    (hn : ‖C-K‖≤nativeBishopCRFrozenEpsilon B K) :
    nativeBishopCRMetricSquare B K (q-K p)≤
      2*nativeBishopCRMetricSquare B K (q-C p)+
        (1/2:ℝ)*(nativeBishopCRMetricSquare B K p+nativeBishopCRMetricSquare B K q) := by
  let L := nativeBishopCRMetricLower B
  let U := nativeBishopCRMetricUpper B K
  let ε := nativeBishopCRFrozenEpsilon B K
  let Q := nativeBishopCRMetricSquare B K
  let D := C-K
  have h := native_bishop_CR_frozen_metric_positive_constants B K
  have th := native_bishop_frozen_CR_perturbation_threshold B K
  have hp : ‖D p‖≤ε*‖p‖ :=
    (D.le_opNorm p).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hp₂ := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [mul_pow] at hp₂
  have hA : 2*Q (D p)≤(1/2:ℝ)*Q p := by
    calc
      _ ≤ 2*(U*‖D p‖^2) := mul_le_mul_of_nonneg_left
        (native_bishop_CR_frozen_metric_bounds B K (D p)).2 (by norm_num)
      _ ≤ 2*(U*(ε^2*‖p‖^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp₂ h.2.le) (by norm_num)
      _ ≤ 2*(U*(ε^2*(L*Q p))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (native_bishop_CR_frozen_metric_bounds B K p).1 (sq_nonneg _)) h.2.le) (by norm_num)
      _ = (2*U*L*ε^2)*Q p := by ring
      _ = (1/2:ℝ)*Q p := by rw [th.2]
  have hSum : q-K p=(q-C p)+D p := by
    change q-K p=(q-C p)+(C p-K p)
    abel
  have hQ := native_bishop_CR_frozen_metric_nonneg B K q
  have hAdd := native_bishop_CR_frozen_metric_add_le B K (q-C p) (D p)
  change Q (q-K p)≤2*Q (q-C p)+(1/2:ℝ)*(Q p+Q q)
  rw [hSum]
  linarith

theorem native_bishop_frozen_CR_true_rectangle_absorbs
    (B : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (hK : ∀ v,K (K v)=-v)
    (C : P→F→L[ℝ]F) (f : P→F) (a b c d : ℝ) (hab : a≤b) (hcd : c≤d)
    (hf : ContDiff ℝ ∞ f) (hFace : NativeHoferCRTestZeroFaces f a b c d)
    (hC : ContinuousOn C (nativeHoferCRClosedRectangle a b c d))
    (hNear : ∀ z∈nativeHoferCRClosedRectangle a b c d,‖C z-K‖≤nativeBishopCRFrozenEpsilon B K) :
    nativeHoferCRRectIntegral a b c d
        (fun z=>‖fderiv ℝ f z domainS‖^2+‖fderiv ℝ f z domainT‖^2)≤
      (4*nativeBishopCRMetricLower B*nativeBishopCRMetricUpper B K)*
        nativeHoferCRRectIntegral a b c d (fun z=>‖fderiv ℝ f z domainT-C z (fderiv ℝ f z domainS)‖^2) := by
  let Q := nativeBishopCRMetricSquare B K
  let L := nativeBishopCRMetricLower B
  let U := nativeBishopCRMetricUpper B K
  let p := nativeBishopCRJet f domainS
  let q := nativeBishopCRJet f domainT
  let R := fun z=>q z-C z (p z)
  let G := fun z=>Q (p z)+Q (q z)
  let H := fun z=>Q (q z-K (p z))
  let E := fun z=>‖p z‖^2+‖q z‖^2
  let μ := nativeHoferCRRectMeasure a b c d
  have hp : Continuous p := native_hofer_CR_test_partial_continuous f hf domainS
  have hq : Continuous q := native_hofer_CR_test_partial_continuous f hf domainT
  have hQ : Continuous Q := native_bishop_CR_frozen_metric_continuous B K
  have hR : ContinuousOn R (nativeHoferCRClosedRectangle a b c d) :=
    hq.continuousOn.sub (hC.clm_apply hp.continuousOn)
  have hG : Integrable G μ := native_hofer_CR_rectangle_integrable a b c d _
    ((hQ.comp hp).add (hQ.comp hq)).continuousOn
  have hH : Integrable H μ := native_hofer_CR_rectangle_integrable a b c d _
    (hQ.comp (hq.sub (K.continuous.comp hp))).continuousOn
  have hF : Integrable (Q∘R) μ := native_hofer_CR_rectangle_integrable a b c d _
    (hQ.comp_continuousOn hR)
  have hEn : Integrable E μ := native_hofer_CR_rectangle_integrable a b c d _
    ((hp.norm.pow 2).add (hq.norm.pow 2)).continuousOn
  have hREn : Integrable (fun z=>‖R z‖^2) μ := native_hofer_CR_rectangle_integrable a b c d _ (hR.norm.pow 2)
  have hBall : ∀ᵐ z ∂μ,z∈nativeHoferCRClosedRectangle a b c d :=
    (ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)).mono
      (native_hofer_CR_rectangle_subset_closed a b c d)
  have hIneq : (∫ z,H z ∂μ)≤2*(∫ z,Q (R z) ∂μ)+(1/2:ℝ)*(∫ z,G z ∂μ) := by
    have h := integral_mono_ae hH ((hF.const_mul 2).add (hG.const_mul (1/2:ℝ)))
      (hBall.mono (fun z hz=>native_bishop_frozen_CR_pointwise_perturbation B K
        (C z) (p z) (q z) (hNear z hz)))
    rwa [integral_add' (hF.const_mul 2) (hG.const_mul (1/2:ℝ)),integral_const_mul,integral_const_mul] at h
  have hId : (∫ z,H z ∂μ)=∫ z,G z ∂μ :=
    native_bishop_frozen_CR_true_rectangle_metric_identity B K hK f hf a b c d hab hcd hFace
  rw [hId] at hIneq
  have hAbsorb : (∫ z,G z ∂μ)≤4*(∫ z,Q (R z) ∂μ) := by linarith
  have hLower : (∫ z,E z ∂μ)≤L*(∫ z,G z ∂μ) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hEn (hG.const_mul L)
    apply ae_of_all
    intro z
    change ‖p z‖^2+‖q z‖^2≤L*(Q (p z)+Q (q z))
    rw [mul_add]
    exact add_le_add (native_bishop_CR_frozen_metric_bounds B K (p z)).1
      (native_bishop_CR_frozen_metric_bounds B K (q z)).1
  have hUpper : (∫ z,Q (R z) ∂μ)≤U*(∫ z,‖R z‖^2 ∂μ) := by
    rw [←integral_const_mul]
    exact integral_mono_ae hF (hREn.const_mul U)
      (ae_of_all _ (fun z=>(native_bishop_CR_frozen_metric_bounds B K (R z)).2))
  have hL : 0≤L := (native_bishop_CR_frozen_metric_positive_constants B K).1.le
  change (∫ z,E z ∂μ)≤(4*L*U)*(∫ z,‖R z‖^2 ∂μ)
  calc
    _ ≤ L*(∫ z,G z ∂μ) := hLower
    _ ≤ L*(4*(∫ z,Q (R z) ∂μ)) := mul_le_mul_of_nonneg_left hAbsorb hL
    _ ≤ L*(4*(U*(∫ z,‖R z‖^2 ∂μ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUpper (by norm_num)) hL
    _ = _ := by ring

#print axioms native_bishop_frozen_CR_perturbation_threshold
#print axioms native_bishop_frozen_CR_true_rectangle_absorbs
end CannasHarness.Smooth.Ch11HoferNativeBubble
