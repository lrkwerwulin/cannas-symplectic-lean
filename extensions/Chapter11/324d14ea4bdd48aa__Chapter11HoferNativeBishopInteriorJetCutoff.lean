import CannasHarness.Chapter11HoferNativeBishopFrozenCRPerturbation

/-! Local smooth jets on an actual interior window acquire analytic
L² bounds after one true compact cutoff, using only their actual
variable-coefficient signed equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Filter Metric Function MeasureTheory Topology
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

def nativeBishopCRTrueInteriorJetEnergy (q : P→F) (p : P) (r : ℝ) : ℝ :=
  ∫ z in ball p r,(‖fderiv ℝ q z domainS‖^2+‖fderiv ℝ q z domainT‖^2) ∂ν

def nativeBishopCRInteriorCutoffCap (B : Module.Basis ι ℝ F) (K : F→L[ℝ]F)
    (b D C G M : ℝ) : ℝ :=
  (4*nativeBishopCRMetricLower B*nativeBishopCRMetricUpper B K)*
    ((2*b)^2*(M+(1+C)*D*G)^2)

omit [FiniteDimensional ℝ F] in
theorem native_bishop_CR_interior_cutoff_extension
    (χ : P→ℝ) (q : P→F) {U : Set P} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (hq : ContDiffOn ℝ ∞ q U) (hS : tsupport χ⊆U) :
    ContDiff ℝ ∞ (fun z=>χ z • q z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z∈tsupport χ
  · exact hχ.contDiffAt.smul ((hq z (hS hz)).contDiffAt (hU.mem_nhds (hS hz)))
  · have hN : ∀ᶠ y in 𝓝 z,y∈(tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl.mem_nhds hz
    have hEq : (fun y=>χ y • q y) =ᶠ[𝓝 z] (fun _:P=>(0:F)) := by
      filter_upwards [hN] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
    exact (contDiff_const (c:=(0:F))).contDiffAt.congr_of_eventuallyEq hEq

omit [FiniteDimensional ℝ F] in
theorem native_bishop_CR_interior_cutoff_product_residual
    (χ : P→ℝ) (q : P→F) (C : F→L[ℝ]F) (z : P)
    (hχ : DifferentiableAt ℝ χ z) (hq : DifferentiableAt ℝ q z) :
    let v := fun y=>χ y • q y
    fderiv ℝ v z domainT-C (fderiv ℝ v z domainS)=
      χ z • (fderiv ℝ q z domainT-C (fderiv ℝ q z domainS))+
        (fderiv ℝ χ z domainT) • q z-(fderiv ℝ χ z domainS) • C (q z) := by
  intro v
  have hD := hχ.hasFDerivAt.smul hq.hasFDerivAt
  change HasFDerivAt v _ z at hD
  rw [hD.fderiv]
  change (χ z • fderiv ℝ q z domainT+(fderiv ℝ χ z domainT) • q z)-
    C (χ z • fderiv ℝ q z domainS+(fderiv ℝ χ z domainS) • q z)=_
  simp only [map_add,ContinuousLinearMap.map_smul,smul_sub]
  abel

theorem native_bishop_CR_interior_cutoff_original_jet_bound
    (B : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (hK : ∀ v,K (K v)=-v)
    (C : P→F→L[ℝ]F) (q F₀ : P→F) (p : P) (R r b : ℝ) (hr : 0<r) (hrb : r<b) (hbR : b<R)
    (hq : ContDiffOn ℝ ∞ q (ball p R))
    (hC : ContinuousOn C (closedBall p b))
    (hNear : ∀ z∈closedBall p b,‖C z-K‖≤nativeBishopCRFrozenEpsilon B K)
    (hEq : ∀ z∈closedBall p b,fderiv ℝ q z domainT-C z (fderiv ℝ q z domainS)=F₀ z)
    (χ : P→ℝ) (hχ : ContDiff ℝ ∞ χ) (hχS : tsupport χ⊆ball p b)
    (hχP : EqOn χ (fun _=>(1:ℝ)) (ball p r))
    (D C₀ G M : ℝ) (hD : 0≤D) (hC₀ : 0≤C₀)
    (hCaps : ∀ z∈closedBall p b,‖χ z‖≤1 ∧ ‖fderiv ℝ χ z‖≤D ∧ ‖C z‖≤C₀ ∧ ‖q z‖≤G ∧ ‖F₀ z‖≤M) :
    nativeBishopCRTrueInteriorJetEnergy q p r≤nativeBishopCRInteriorCutoffCap B K b D C₀ G M := by
  let a := p.1-b
  let a' := p.1+b
  let c := p.2-b
  let d := p.2+b
  let W := nativeHoferCRTestRectangle a a' c d
  let μ := nativeHoferCRRectMeasure a a' c d
  let v := fun z=>χ z • q z
  let E := fun z=>‖fderiv ℝ v z domainS‖^2+‖fderiv ℝ v z domainT‖^2
  let Rv := fun z=>fderiv ℝ v z domainT-C z (fderiv ℝ v z domainS)
  let cap := M+(1+C₀)*D*G
  have hb : 0<b := hr.trans hrb
  have ha : a≤a' := by dsimp [a,a']; linarith
  have hc : c≤d := by dsimp [c,d]; linarith
  have hOpen : Ioo a a'×ˢIoo c d=ball p b := by
    change Ioo (p.1-b) (p.1+b)×ˢIoo (p.2-b) (p.2+b)=ball p b
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hRect : nativeHoferCRClosedRectangle a a' c d=closedBall p b := by
    change Icc (p.1-b) (p.1+b)×ˢIcc (p.2-b) (p.2+b)=closedBall p b
    rw [←Real.closedBall_eq_Icc,←Real.closedBall_eq_Icc,closedBall_prod_same]
  have hbR' : ball p b⊆ball p R := ball_subset_ball hbR.le
  have hV : ContDiff ℝ ∞ v := native_bishop_CR_interior_cutoff_extension χ q isOpen_ball hχ hq
    (hχS.trans hbR')
  have hFaceV : NativeHoferCRTestZeroFaces v a a' c d := by
    have h₀ (z : P) (hz : z∉Ioo a a'×ˢIoo c d) : v z=0 := by
      have hOut : z∉tsupport χ := fun h=>hz (hOpen.symm ▸ hχS h)
      change χ z • q z=0
      rw [image_eq_zero_of_notMem_tsupport hOut,zero_smul]
    exact ⟨fun t _=>h₀ (a,t) (fun h=>(lt_irrefl a) h.1.1),
      fun t _=>h₀ (a',t) (fun h=>(lt_irrefl a') h.1.2),
      fun s _=>h₀ (s,c) (fun h=>(lt_irrefl c) h.2.1),
      fun s _=>h₀ (s,d) (fun h=>(lt_irrefl d) h.2.2)⟩
  have hAbs := native_bishop_frozen_CR_true_rectangle_absorbs B K hK C v a a' c d ha hc
    hV hFaceV (hRect.symm ▸ hC) (hRect.symm ▸ hNear)
  have hInd : ball p r⊆W := by
    have hsub : Ioo a a'×ˢIoo c d⊆W := Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
    exact (ball_subset_ball hrb.le).trans (hOpen ▸ hsub)
  have hE : Integrable E μ := native_hofer_CR_rectangle_integrable a a' c d _
    (((native_hofer_CR_test_partial_continuous v hV domainS).norm.pow 2).add
      ((native_hofer_CR_test_partial_continuous v hV domainT).norm.pow 2)).continuousOn
  have hEqE : EqOn (fun z=>‖fderiv ℝ q z domainS‖^2+‖fderiv ℝ q z domainT‖^2) E (ball p r) := by
    intro z hz
    have hLoc : v =ᶠ[𝓝 z] q := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      change χ y • q y=q y
      rw [hχP hy,one_smul]
    have hdQ := ((hq z (ball_subset_ball (hrb.trans hbR).le hz)).contDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball (hrb.trans hbR).le hz))).differentiableAt (by simp)
    have hd := (hdQ.hasFDerivAt.congr_of_eventuallyEq hLoc).fderiv
    simp only [E,hd]
  have hEnergyLe : nativeBishopCRTrueInteriorJetEnergy q p r≤∫ z,E z ∂μ := by
    change (∫ z in ball p r,‖fderiv ℝ q z domainS‖^2+‖fderiv ℝ q z domainT‖^2 ∂ν)≤∫ z in W,E z ∂ν
    rw [setIntegral_congr_fun measurableSet_ball hEqE]
    exact setIntegral_mono_set hE (ae_of_all _ (fun z=>add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (ae_of_all _ hInd)
  have hpt (z : P) (hz : z∈closedBall p b) : ‖Rv z‖≤cap := by
    have hzR : z∈ball p R := closedBall_subset_ball hbR hz
    have hdq := ((hq z hzR).contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt (by simp)
    have hdc := hχ.differentiable (by simp) z
    obtain ⟨hv₀,hD₀,hCz,hqz,hFz⟩ := hCaps z hz
    have hS : ‖domainS‖=1 := by norm_num [domainS,Prod.norm_mk]
    have hT : ‖domainT‖=1 := by norm_num [domainT,Prod.norm_mk]
    have hDs : ‖fderiv ℝ χ z domainS‖≤D :=
      ((fderiv ℝ χ z).le_opNorm _).trans (by rw [hS,mul_one]; exact hD₀)
    have hDt : ‖fderiv ℝ χ z domainT‖≤D :=
      ((fderiv ℝ χ z).le_opNorm _).trans (by rw [hT,mul_one]; exact hD₀)
    have hCq : ‖C z (q z)‖≤C₀*G := ((C z).le_opNorm _).trans
      (mul_le_mul hCz hqz (norm_nonneg _) hC₀)
    change ‖fderiv ℝ (fun y=>χ y • q y) z domainT-C z (fderiv ℝ (fun y=>χ y • q y) z domainS)‖≤_
    rw [native_bishop_CR_interior_cutoff_product_residual χ q (C z) z hdc hdq,hEq z hz]
    calc
      _ ≤ ‖(χ z) • F₀ z+(fderiv ℝ χ z domainT) • q z‖+
          ‖(fderiv ℝ χ z domainS) • C z (q z)‖ := norm_sub_le _ _
      _ ≤ (‖(χ z) • F₀ z‖+‖(fderiv ℝ χ z domainT) • q z‖)+
          ‖(fderiv ℝ χ z domainS) • C z (q z)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (1*M+D*G)+D*(C₀*G) := by
        simp only [norm_smul]
        exact add_le_add (add_le_add (mul_le_mul hv₀ hFz (norm_nonneg _) (by norm_num))
          (mul_le_mul hDt hqz (norm_nonneg _) hD)) (mul_le_mul hDs hCq (norm_nonneg _) hD)
      _ = cap := by dsimp [cap]; ring
  have hFinite : ν W≠⊤ := by
    change ν (Ioc a a'×ˢIoc c d)≠⊤
    rw [Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hFinite
  have hRV : ContinuousOn Rv (nativeHoferCRClosedRectangle a a' c d) :=
    (native_hofer_CR_test_partial_continuous v hV domainT).continuousOn.sub
      ((hRect.symm ▸ hC).clm_apply (native_hofer_CR_test_partial_continuous v hV domainS).continuousOn)
  have hRI : Integrable (fun z=>‖Rv z‖^2) μ :=
    native_hofer_CR_rectangle_integrable a a' c d _ (hRV.norm.pow 2)
  have hA : (∫ z,‖Rv z‖^2 ∂μ)≤∫ _ : P,cap^2 ∂μ := by
    apply integral_mono_ae hRI (integrable_const _)
    filter_upwards [ae_restrict_mem (μ:=ν) (native_hofer_CR_rectangle_measurable a a' c d)] with z hz
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt z (hRect ▸ native_hofer_CR_rectangle_subset_closed a a' c d hz)) 2
  have hμ : μ.real univ=(2*b)^2 := by
    change ((ν).restrict W).real univ=(2*b)^2
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    change (ν (Ioc a a'×ˢIoc c d)).toReal=(2*b)^2
    rw [Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha),ENNReal.toReal_ofReal (sub_nonneg.mpr hc)]
    dsimp [a,a',c,d]
    ring
  rw [integral_const,smul_eq_mul,hμ] at hA
  have hConst := native_bishop_CR_frozen_metric_positive_constants B K
  exact hEnergyLe.trans (hAbs.trans (mul_le_mul_of_nonneg_left hA
    (mul_nonneg (mul_nonneg (by norm_num) hConst.1.le) hConst.2.le)))

#print axioms native_bishop_CR_interior_cutoff_extension
#print axioms native_bishop_CR_interior_cutoff_product_residual
#print axioms native_bishop_CR_interior_cutoff_original_jet_bound
end CannasHarness.Smooth.Ch11HoferNativeBubble
