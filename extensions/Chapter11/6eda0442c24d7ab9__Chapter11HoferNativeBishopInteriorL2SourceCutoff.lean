import CannasHarness.Chapter11HoferNativeBishopSecondForceIntegral
import CannasHarness.Chapter11HoferNativeCRSmoothRectangleEnergyModulus

/-! Apply the actual nonorthogonal frozen CR estimate to a real
small-source cutoff with L² forcing, rather than requiring that
the forcing or the differentiated jet be pointwise bounded. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19200000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

structure NativeBishopCRInteriorSmoothCut (p : P) (r b : ℝ) (χ : P→ℝ) (D : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  support : tsupport χ⊆ball p b
  plateau : EqOn χ (fun _=>(1:ℝ)) (ball p r)
  d_nonneg : 0≤D
  cap : ∀ z∈closedBall p b,‖χ z‖≤1 ∧ ‖fderiv ℝ χ z‖≤D

theorem native_bishop_CR_interior_smooth_cut_exists (p : P) (r b : ℝ) (hr : 0<r) (hrb : r<b) :
    ∃ (χ : P→ℝ) (D : ℝ),NativeBishopCRInteriorSmoothCut p r b χ D := by
  let β := (r+b)/2
  have hβr : r<β := by dsimp [β]; linarith
  have hβb : β<b := by dsimp [β]; linarith
  let ψ : ContDiffBump p := ⟨r,β,hr,hβr⟩
  let χ := (ψ : P→ℝ)
  have hχ : ContDiff ℝ ∞ χ := ψ.contDiff
  obtain ⟨D,hD⟩ := (isCompact_closedBall p b).bddAbove_image
    ((hχ.continuous_fderiv (by simp)).norm.continuousOn)
  refine ⟨χ,max 0 D,hχ,?_,?_,le_max_left _ _,?_⟩
  · rw [ψ.tsupport_eq]; exact closedBall_subset_ball hβb
  · exact fun _ hz=>ψ.one_of_mem_closedBall (ball_subset_closedBall hz)
  · intro z hz
    refine ⟨?_,(hD (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩
    change |ψ z|≤1
    rw [abs_of_nonneg ψ.nonneg]
    exact ψ.le_one

def nativeBishopCRHigherCutoffBudget (B : Module.Basis ι ℝ F) (K : F→L[ℝ]F)
    (D C₀ H F₂ : ℝ) : ℝ :=
  (8*nativeBishopCRMetricLower B*nativeBishopCRMetricUpper B K)*(F₂+((1+C₀)*D)^2*H)

theorem native_bishop_CR_higher_cutoff_budget_mono
    (B : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (D C₀ : ℝ) {H H' F₂ F₂' : ℝ}
    (hH : H≤H') (hF : F₂≤F₂') :
    nativeBishopCRHigherCutoffBudget B K D C₀ H F₂≤nativeBishopCRHigherCutoffBudget B K D C₀ H' F₂' := by
  have hc := native_bishop_CR_frozen_metric_positive_constants B K
  exact mul_le_mul_of_nonneg_left (add_le_add hF (mul_le_mul_of_nonneg_left hH (sq_nonneg _)))
    (mul_nonneg (mul_nonneg (by norm_num) hc.1.le) hc.2.le)

omit [FiniteDimensional ℝ F] [NormedSpace ℝ F] in
theorem native_bishop_CR_local_square_integral_mono
    (q : P→F) (p : P) {r b : ℝ} (hr : r≤b)
    (hq : Integrable (fun z=>‖q z‖^2) ((ν).restrict (ball p b))) :
    nativeBishopCRLocalSquareIntegral q p r≤nativeBishopCRLocalSquareIntegral q p b :=
  setIntegral_mono_set hq (ae_of_all _ (fun _=>sq_nonneg _)) (ae_of_all _ (ball_subset_ball hr))

omit [FiniteDimensional ℝ F] in
theorem native_bishop_CR_residual_continuous_on_subwindow
    (C : P→F→L[ℝ]F) (q F₂ : P→F) (p : P) (R b : ℝ) (hbR : b<R)
    (hq : ContDiffOn ℝ ∞ q (ball p R))
    (hC : ContinuousOn C (closedBall p b))
    (hEq : ∀ z∈closedBall p b,fderiv ℝ q z domainT-C z (fderiv ℝ q z domainS)=F₂ z) :
    ContinuousOn F₂ (closedBall p b) := by
  have h (e : P) : ContinuousOn (nativeBishopCRJet q e) (closedBall p b) :=
    (native_bishop_actual_CR_jet_smoothOn isOpen_ball hq e).continuousOn.mono (closedBall_subset_ball hbR)
  exact ((h domainT).sub (hC.clm_apply (h domainS))).congr (fun z hz=>(hEq z hz).symm)

theorem native_bishop_CR_interior_L2_source_cutoff
    (B : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (hK : ∀ v,K (K v)=-v)
    (C : P→F→L[ℝ]F) (q F₂ : P→F) (p : P) (R r b : ℝ) (hr : 0<r) (hrb : r<b) (hbR : b<R)
    (hq : ContDiffOn ℝ ∞ q (ball p R))
    (hC : ContinuousOn C (closedBall p b))
    (hNear : ∀ z∈closedBall p b,‖C z-K‖≤nativeBishopCRFrozenEpsilon B K)
    (hEq : ∀ z∈closedBall p b,fderiv ℝ q z domainT-C z (fderiv ℝ q z domainS)=F₂ z)
    (χ : P→ℝ) (D C₀ : ℝ) (hχ : NativeBishopCRInteriorSmoothCut p r b χ D)
    (hOp : ∀ z∈closedBall p b,‖C z‖≤C₀) :
    nativeBishopCRTrueInteriorJetEnergy q p r≤nativeBishopCRHigherCutoffBudget B K D C₀
      (nativeBishopCRLocalSquareIntegral q p b) (nativeBishopCRLocalSquareIntegral F₂ p b) := by
  let a := p.1-b
  let a' := p.1+b
  let c := p.2-b
  let d := p.2+b
  let μ := (ν).restrict (ball p b)
  let v := fun z=>χ z • q z
  let E := fun z=>‖fderiv ℝ v z domainS‖^2+‖fderiv ℝ v z domainT‖^2
  let Rv := fun z=>fderiv ℝ v z domainT-C z (fderiv ℝ v z domainS)
  let L := nativeBishopCRMetricLower B
  let U := nativeBishopCRMetricUpper B K
  let S := (1+C₀)*D
  have hb₀ : 0≤b := (hr.trans hrb).le
  have ha : a≤a' := by dsimp [a,a']; linarith
  have hc : c≤d := by dsimp [c,d]; linarith
  have hRect : nativeHoferCRClosedRectangle a a' c d=closedBall p b :=
    native_hofer_CR_closed_centered_rectangle_eq p b
  have hMu : nativeHoferCRRectMeasure a a' c d=μ := native_hofer_CR_centered_rect_restrict_eq p b
  have hOb : Ioo a a'×ˢIoo c d=ball p b := by
    change Ioo (p.1-b) (p.1+b)×ˢIoo (p.2-b) (p.2+b)=ball p b
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hV : ContDiff ℝ ∞ v := native_bishop_CR_interior_cutoff_extension χ q isOpen_ball hχ.smooth hq
    (hχ.support.trans (ball_subset_ball hbR.le))
  have hFace : NativeHoferCRTestZeroFaces v a a' c d := by
    have h₀ (z : P) (hz : z∉Ioo a a'×ˢIoo c d) : v z=0 := by
      have hn : z∉tsupport χ := fun h=>hz (hOb.symm ▸ hχ.support h)
      change χ z • q z=0
      rw [image_eq_zero_of_notMem_tsupport hn,zero_smul]
    exact ⟨fun t _=>h₀ (a,t) (fun h=>(lt_irrefl a) h.1.1),
      fun t _=>h₀ (a',t) (fun h=>(lt_irrefl a') h.1.2),
      fun s _=>h₀ (s,c) (fun h=>(lt_irrefl c) h.2.1),
      fun s _=>h₀ (s,d) (fun h=>(lt_irrefl d) h.2.2)⟩
  have hAbs := native_bishop_frozen_CR_true_rectangle_absorbs B K hK C v a a' c d ha hc
    hV hFace (hRect.symm ▸ hC) (hRect.symm ▸ hNear)
  unfold nativeHoferCRRectIntegral at hAbs
  rw [hMu] at hAbs
  have hE₀ : Integrable E μ :=
    (native_bishop_CR_local_square_integrable (nativeBishopCRJet v domainS) p b
      (native_hofer_CR_test_partial_continuous v hV domainS).continuousOn).add
        (native_bishop_CR_local_square_integrable (nativeBishopCRJet v domainT) p b
          (native_hofer_CR_test_partial_continuous v hV domainT).continuousOn)
  have hE : nativeBishopCRTrueInteriorJetEnergy q p r≤∫ z,E z ∂μ := by
    have hEqE : EqOn (fun z=>‖fderiv ℝ q z domainS‖^2+‖fderiv ℝ q z domainT‖^2) E (ball p r) := by
      intro z hz
      have hLoc : v =ᶠ[𝓝 z] q := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy
        change χ y • q y=q y
        rw [hχ.plateau hy,one_smul]
      have hzR := ball_subset_ball (hrb.trans hbR).le hz
      have hdQ := ((hq z hzR).contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt (by simp)
      have hd := (hdQ.hasFDerivAt.congr_of_eventuallyEq hLoc).fderiv
      simp only [E,hd]
    change (∫ z in ball p r,‖fderiv ℝ q z domainS‖^2+‖fderiv ℝ q z domainT‖^2 ∂ν)≤∫ z in ball p b,E z ∂ν
    rw [setIntegral_congr_fun measurableSet_ball hEqE]
    exact setIntegral_mono_set hE₀ (ae_of_all _ (fun _=>add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (ae_of_all _ (ball_subset_ball hrb.le))
  have hPt (z : P) (hz : z∈closedBall p b) : ‖Rv z‖^2≤2*(‖F₂ z‖^2+S^2*‖q z‖^2) := by
    have hzR := closedBall_subset_ball hbR hz
    have hdQ := ((hq z hzR).contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt (by simp)
    have hdχ := hχ.smooth.differentiable (by simp) z
    have hs : ‖fderiv ℝ χ z domainS‖≤D := ((fderiv ℝ χ z).le_opNorm_of_le
      native_bishop_CR_euclidean_axis_norms.1.le).trans (by rw [mul_one]; exact (hχ.cap z hz).2)
    have ht : ‖fderiv ℝ χ z domainT‖≤D := ((fderiv ℝ χ z).le_opNorm_of_le
      native_bishop_CR_euclidean_axis_norms.2.le).trans (by rw [mul_one]; exact (hχ.cap z hz).2)
    have hR : ‖Rv z‖≤‖F₂ z‖+S*‖q z‖ := by
      change ‖fderiv ℝ (fun y=>χ y • q y) z domainT-C z (fderiv ℝ (fun y=>χ y • q y) z domainS)‖≤_
      rw [native_bishop_CR_interior_cutoff_product_residual χ q (C z) z hdχ hdQ,hEq z hz]
      have hQ : ‖C z (q z)‖≤C₀*‖q z‖ :=
        ((C z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hOp z hz) (norm_nonneg _))
      calc
        _≤‖χ z • F₂ z+(fderiv ℝ χ z domainT) • q z‖+
            ‖(fderiv ℝ χ z domainS) • C z (q z)‖ := norm_sub_le _ _
        _≤‖χ z • F₂ z‖+‖(fderiv ℝ χ z domainT) • q z‖+
            ‖(fderiv ℝ χ z domainS) • C z (q z)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _≤1*‖F₂ z‖+D*‖q z‖+D*(C₀*‖q z‖) := by
          simp only [norm_smul]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hχ.cap z hz).1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (mul_le_mul hs hQ (norm_nonneg _) hχ.d_nonneg)
        _=_ := by dsimp [S]; ring
    have hP := pow_le_pow_left₀ (norm_nonneg _) hR 2
    calc
      _≤(‖F₂ z‖+S*‖q z‖)^2 := hP
      _≤2*(‖F₂ z‖^2+S^2*‖q z‖^2) := by nlinarith only [sq_nonneg (‖F₂ z‖-S*‖q z‖)]
  have iQ : Integrable (fun z=>‖q z‖^2) μ := native_bishop_CR_local_square_integrable q p b
    (hq.continuousOn.mono (closedBall_subset_ball hbR))
  have iF : Integrable (fun z=>‖F₂ z‖^2) μ := native_bishop_CR_local_square_integrable F₂ p b
    (native_bishop_CR_residual_continuous_on_subwindow C q F₂ p R b hbR hq hC hEq)
  have iR : Integrable (fun z=>‖Rv z‖^2) μ := native_bishop_CR_local_square_integrable Rv p b
    ((native_hofer_CR_test_partial_continuous v hV domainT).continuousOn.sub
      (hC.clm_apply (native_hofer_CR_test_partial_continuous v hV domainS).continuousOn))
  have hR : (∫ z,‖Rv z‖^2 ∂μ)≤∫ z,2*(‖F₂ z‖^2+S^2*‖q z‖^2) ∂μ := by
    apply integral_mono_ae iR ((iF.add (iQ.const_mul (S^2))).const_mul 2)
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=b))] with z hz
    exact hPt z (ball_subset_closedBall hz)
  rw [integral_const_mul,integral_add iF (iQ.const_mul (S^2)),integral_const_mul] at hR
  have hPos := native_bishop_CR_frozen_metric_positive_constants B K
  change nativeBishopCRTrueInteriorJetEnergy q p r≤(8*L*U)*
    ((∫ z,‖F₂ z‖^2 ∂μ)+S^2*(∫ z,‖q z‖^2 ∂μ))
  calc
    _ ≤ ∫ z,E z ∂μ := hE
    _ ≤ (4*L*U)*(∫ z,‖Rv z‖^2 ∂μ) := hAbs
    _ ≤ (4*L*U)*(2*((∫ z,‖F₂ z‖^2 ∂μ)+S^2*(∫ z,‖q z‖^2 ∂μ))) :=
      mul_le_mul_of_nonneg_left hR (mul_nonneg (mul_nonneg (by norm_num) hPos.1.le) hPos.2.le)
    _ = _ := by ring

#print axioms native_bishop_CR_interior_smooth_cut_exists
#print axioms native_bishop_CR_interior_L2_source_cutoff
end CannasHarness.Smooth.Ch11HoferNativeBubble
