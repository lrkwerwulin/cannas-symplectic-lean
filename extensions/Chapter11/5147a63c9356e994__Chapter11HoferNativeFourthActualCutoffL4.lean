import CannasHarness.Chapter11HoferNativeFourthRectangularL4
import CannasHarness.Chapter11HoferNativeBishopInteriorL2SourceCutoff

/-! Transfer the real rectangular bound to one actual compact
cutoff of one scalar jet, controlling the product derivative by
the true original derivative-and-value budget. In particular the
cutoff does not supply a hidden L⁴ assumption on the original jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19800000
set_option synthInstance.maxHeartbeats 1190000
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

private theorem native_square_le_of_abs_le (x y : ℝ) (h : |x|≤y) : x^2≤y^2 := by
  rw [←sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

theorem native_bishop_actual_scalar_cutoff_local_L4_bound
    (q χ : P→ℝ) (p : P) (r b R D : ℝ) (hrb : r<b) (hbR : b<R)
    (hCut : NativeBishopCRInteriorSmoothCut p r b χ D)
    (hq : ContDiffOn ℝ ∞ q (ball p R)) :
    let H : P→ℝ := fun z=>(1+2*D^2)*(q z)^2+
      2*((fderiv ℝ q z domainS)^2+(fderiv ℝ q z domainT)^2)
    (∫ z in ball p r,(q z)^4 ∂ν)≤(∫ z in ball p b,H z ∂ν)^2 := by
  intro H
  let a := p.1-b
  let a' := p.1+b
  let c := p.2-b
  let d := p.2+b
  let W := nativeHoferCRTestRectangle a a' c d
  let v : P→ℝ := fun z=>χ z*q z
  let E : P→(P→ℝ) := fun e z=>(v z)^2+(fderiv ℝ v z e)^2
  let cap := ∫ z in ball p b,H z ∂ν
  have hOpen : Ioo a a'×ˢIoo c d=ball p b := by
    change Ioo (p.1-b) (p.1+b)×ˢIoo (p.2-b) (p.2+b)=ball p b
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hSub : ball p b⊆W := hOpen ▸ Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
  have hV : ContDiff ℝ ∞ v := by
    simpa only [v,smul_eq_mul] using native_bishop_CR_interior_cutoff_extension χ q isOpen_ball
      hCut.smooth hq (hCut.support.trans (ball_subset_ball hbR.le))
  have hZero (z : P) (hz : z∉ball p b) :
      v z=0 ∧ fderiv ℝ v z=0 := by
    have hzs : z∉tsupport χ := fun hz'=>hz (hCut.support hz')
    have hN : ∀ᶠ y in 𝓝 z,y∈(tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl.mem_nhds hzs
    have hLoc : v =ᶠ[𝓝 z] (fun _=>0) := by
      filter_upwards [hN] with y hy
      change χ y*q y=0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
    exact ⟨hLoc.eq_of_nhds,hLoc.fderiv_eq.trans (fderiv_const_apply 0)⟩
  have hL (y : ℝ) : v (a,y)=0 :=
    (hZero (a,y) (fun hz=>(lt_irrefl a) ((hOpen.symm ▸ hz).1.1))).1
  have hB (x : ℝ) : v (x,c)=0 :=
    (hZero (x,c) (fun hz=>(lt_irrefl c) ((hOpen.symm ▸ hz).2.1))).1
  have hL4 := native_hofer_actual_C1_rectangle_L4_from_true_gradient v
    (hV.of_le (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞)≤⊤)))
    a a' c d (fun y _=>hL y) (fun x _=>hB x)
  have hCpt : closedBall p b⊆ball p R := closedBall_subset_ball hbR
  have hQC : ContinuousOn q (closedBall p b) := hq.continuousOn.mono hCpt
  have hDC (e : P) : ContinuousOn (fun z=>fderiv ℝ q z e) (closedBall p b) := by
    intro z hz
    have hd := ((hq z (hCpt hz)).contDiffAt (isOpen_ball.mem_nhds (hCpt hz))).continuousAt_fderiv (by simp)
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  have hHI : IntegrableOn H (ball p b) ν :=
    ((((hQC.pow 2).const_mul (1+2*D^2)).add
      (((hDC domainS).pow 2).add ((hDC domainT).pow 2) |>.const_mul 2)).integrableOn_compact
      (isCompact_closedBall p b)).mono_set ball_subset_closedBall
  have hCap0 : 0≤cap := setIntegral_nonneg measurableSet_ball (fun z _=>by dsimp [H]; positivity)
  have hEpoint (e : P) (he : e=domainS ∨ e=domainT) (z : P) (hz : z∈ball p b) : E e z≤H z := by
    have hdq := ((hq z (ball_subset_ball hbR.le hz)).contDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball hbR.le hz))).differentiableAt (by simp)
    have hdχ := hCut.smooth.differentiable (by simp) z
    have hd := hdχ.hasFDerivAt.smul hdq.hasFDerivAt
    have hdV : fderiv ℝ v z e=χ z*fderiv ℝ q z e+fderiv ℝ χ z e*q z := by
      change HasFDerivAt v _ z at hd
      rw [hd.fderiv]; rfl
    have he1 : ‖e‖=1 := by
      rcases he with rfl|rfl
      · exact native_bishop_CR_euclidean_axis_norms.1
      · exact native_bishop_CR_euclidean_axis_norms.2
    have heχ : ‖fderiv ℝ χ z e‖≤D := ((fderiv ℝ χ z).le_opNorm e).trans
      (by rw [he1,mul_one]; exact (hCut.cap z (ball_subset_closedBall hz)).2)
    have hχ₁ : (χ z)^2≤(1:ℝ)^2 :=
      native_square_le_of_abs_le _ _ (hCut.cap z (ball_subset_closedBall hz)).1
    have hχD : (fderiv ℝ χ z e)^2≤D^2 := native_square_le_of_abs_le _ _ heχ
    have hA : (χ z*q z)^2≤(q z)^2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hχ₁ (sq_nonneg (q z))]
    have hT : (χ z*fderiv ℝ q z e)^2≤(fderiv ℝ q z e)^2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hχ₁ (sq_nonneg (fderiv ℝ q z e))]
    have hC : (fderiv ℝ χ z e*q z)^2≤D^2*(q z)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hχD (sq_nonneg (q z))
    have hE : (fderiv ℝ q z e)^2≤
        (fderiv ℝ q z domainS)^2+(fderiv ℝ q z domainT)^2 := by
      rcases he with rfl|rfl
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    change (χ z*q z)^2+(fderiv ℝ v z e)^2≤_
    rw [hdV]
    dsimp [H]
    nlinarith [sq_nonneg (χ z*fderiv ℝ q z e-fderiv ℝ χ z e*q z)]
  have hELe (e : P) (he : e=domainS ∨ e=domainT) :
      nativeHoferCRRectIntegral a a' c d (E e)≤cap := by
    have heC : Continuous (E e) :=
      (hV.continuous.pow 2).add ((native_hofer_CR_test_partial_continuous v hV e).pow 2)
    have hEI : IntegrableOn (E e) (ball p b) ν :=
      (heC.continuousOn.integrableOn_compact (isCompact_closedBall p b)).mono_set ball_subset_closedBall
    have hEq : (ball p b).indicator (E e)=E e := by
      funext z
      by_cases hz : z∈ball p b
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz]
        simp [(hZero z hz).1,(hZero z hz).2,E]
    change (∫ z in W,E e z ∂ν)≤cap
    rw [←hEq,setIntegral_indicator measurableSet_ball,inter_eq_right.mpr hSub]
    exact setIntegral_mono_on hEI hHI measurableSet_ball (hEpoint e he)
  have hE0 : 0≤nativeHoferCRRectIntegral a a' c d (E domainT) :=
    integral_nonneg (fun z=>add_nonneg (sq_nonneg (v z)) (sq_nonneg (fderiv ℝ v z domainT)))
  have hQr : EqOn (fun z=>(q z)^4) (fun z=>(v z)^4) (ball p r) := by
    intro z hz
    change (q z)^4=(χ z*q z)^4
    rw [hCut.plateau hz,one_mul]
  have hv4 : IntegrableOn (fun z=>(v z)^4) W ν :=
    native_hofer_CR_rectangle_integrable a a' c d _ (hV.continuous.pow 4).continuousOn
  rw [setIntegral_congr_fun measurableSet_ball hQr]
  have hInt : (∫ z in ball p r,(v z)^4 ∂ν)≤nativeHoferCRRectIntegral a a' c d (fun z=>(v z)^4) :=
    setIntegral_mono_set hv4 (ae_of_all _ (fun z=>by positivity))
      (ae_of_all _ ((ball_subset_ball hrb.le).trans hSub))
  refine hInt.trans (hL4.trans ?_)
  exact (mul_le_mul (hELe domainS (.inl rfl)) (hELe domainT (.inr rfl)) hE0 hCap0).trans_eq (by ring)

#print axioms native_bishop_actual_scalar_cutoff_local_L4_bound
end CannasHarness.Smooth.Ch11HoferNativeBubble
