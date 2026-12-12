import CannasHarness.Chapter11HoferNativeCRWeakFirstOrderCutoffLimit

/-! On one genuine open plateau independent of the shift, the two
weak spatial derivatives of each true tangential first-jet increment
have an explicit uniform L² energy budget. This is an estimate of
actual second jets at finite increments, not a third derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_fixed_compact_cutoff_operator_bounds
    (A : P→O) (χ : P→ℝ) (a b c d : ℝ) (hc : ContDiff ℝ 1 χ)
    (hA : ContinuousOn A (nativeHoferCRClosedRectangle a b c d)) :
    ∃ Mχ Ms Mt MA : NNReal,∀ z∈nativeHoferCRClosedRectangle a b c d,
      ‖χ z‖≤(Mχ:ℝ) ∧ ‖fderiv ℝ χ z domainS‖≤(Ms:ℝ) ∧
      ‖fderiv ℝ χ z domainT‖≤(Mt:ℝ) ∧ ‖A z‖≤(MA:ℝ) := by
  have hC : IsCompact (nativeHoferCRClosedRectangle a b c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨u,hu⟩ := hC.exists_bound_of_continuousOn (f:=χ) hc.continuous.continuousOn
  obtain ⟨v,hv⟩ := hC.exists_bound_of_continuousOn
    (f:=fun z=>fderiv ℝ χ z domainS) (native_hofer_CR_C1_partial_continuous χ hc domainS).continuousOn
  obtain ⟨w,hw⟩ := hC.exists_bound_of_continuousOn
    (f:=fun z=>fderiv ℝ χ z domainT) (native_hofer_CR_C1_partial_continuous χ hc domainT).continuousOn
  obtain ⟨m,hm⟩ := hC.exists_bound_of_continuousOn (f:=A) hA
  refine ⟨⟨max 0 u,le_max_left ..⟩,⟨max 0 v,le_max_left ..⟩,⟨max 0 w,le_max_left ..⟩,
    ⟨max 0 m,le_max_left ..⟩,fun z hz=>?_⟩
  exact ⟨(hu z hz).trans (le_max_right ..),(hv z hz).trans (le_max_right ..),
    (hw z hz).trans (le_max_right ..),(hm z hz).trans (le_max_right ..)⟩

theorem actual_native_hofer_reflected_weak_tangential_derivative_energy
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let Q := nativeHoferCRWeakFirst f
    ∃ ε>0,ball p ε⊆U ∧ ∃ γ>0,γ<ε/8 ∧
      ∃ (H : Fin 2→Fin 2→P→W) (B : Fin 2→ℝ),
        (∀ i,0≤B i) ∧ (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        ∀ h : ℝ,h≠0→|h|<ε/4→∀ i,
          (∀ j,MemLp (nativeHoferCRVectorDifference (H i j) domainT h) 2 (Measure.restrict ν (ball p γ))) ∧
          (∫ z in ball p γ,‖nativeHoferCRVectorDifference (H i 0) domainT h z‖^2 ∂ν)+
            (∫ z in ball p γ,‖nativeHoferCRVectorDifference (H i 1) domainT h z‖^2 ∂ν)≤B i := by
  dsimp only
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
  let Q := nativeHoferCRWeakFirst f
  let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
    (nativeHoferCRWeakAxis i) z (Q 0 z)
  obtain ⟨ε,hε,hBU,H,K,M,N,L,hH,hTest,hUniform⟩ :=
    actual_native_hofer_reflected_uniform_tangential_weak_jet_source C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  obtain ⟨τ,hτ,hτU,hNear,_hRectNear⟩ :=
    actual_native_hofer_reflected_coefficient_near_axis_test_L2 C v hU hC hStd hTrace hF hIm p hp hp₀
  let s := min (ε/8) τ/2
  let γ := s/4
  let a := p.1-s
  let b := p.1+s
  let c := p.2-s
  let d := p.2+s
  let T := nativeHoferCRClosedRectangle a b c d
  let R := nativeHoferCRTestRectangle a b c d
  let μ := nativeHoferCRRectMeasure a b c d
  have hmin₀ : 0<min (ε/8) τ := lt_min (by linarith) hτ
  have hmin₁ := min_le_left (ε/8) τ
  have hmin₂ := min_le_right (ε/8) τ
  have hs : 0<s := by dsimp [s]; linarith
  have hγ : 0<γ := by dsimp [γ]; linarith
  have hγ' : γ<ε/8 := by dsimp [γ,s]; linarith
  have hRectClosed : T=closedBall p s := by
    change Icc (p.1-s) (p.1+s)×ˢIcc (p.2-s) (p.2+s)=closedBall p s
    rw [←Real.closedBall_eq_Icc,←Real.closedBall_eq_Icc,closedBall_prod_same]
  have hRectOpen : Ioo a b×ˢIoo c d=ball p s := by
    change Ioo (p.1-s) (p.1+s)×ˢIoo (p.2-s) (p.2+s)=ball p s
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hTm : T⊆ball p (ε/8) := by
    rw [hRectClosed]
    apply closedBall_subset_ball
    dsimp [s]
    linarith
  have hTn : T⊆ball p τ := by
    rw [hRectClosed]
    apply closedBall_subset_ball
    dsimp [s]
    linarith
  have hA := (actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm).continuous.mono
    (hTn.trans hτU)
  let ψ : ContDiffBump p := ⟨γ,s/2,hγ,by dsimp [γ]; linarith⟩
  let χ := (ψ : P→ℝ)
  have hc : ContDiff ℝ 1 χ := ψ.contDiff
  have hχS : tsupport χ⊆Ioo a b×ˢIoo c d := by
    change tsupport (ψ : P→ℝ)⊆_
    rw [ψ.tsupport_eq,hRectOpen]
    exact closedBall_subset_ball (half_lt_self hs)
  have hχOne : EqOn χ (fun _=>(1:ℝ)) (ball p γ) := fun _ hz=>ψ.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hsR : ball p γ⊆R := by
    have hsub : ball p γ⊆Ioo a b×ˢIoo c d := by rw [hRectOpen]; exact ball_subset_ball (by dsimp [γ]; linarith)
    exact hsub.trans (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
  obtain ⟨Mχ,Ms,Mt,MA,hB⟩ := native_hofer_CR_fixed_compact_cutoff_operator_bounds A χ a b c d hc hA
  let L₁ : ℝ := ((Mt:ℝ)+(Ms:ℝ)*(MA:ℝ))^2
  let E (i : Fin 2) : ℝ := ∫ z in ball p (ε/2),‖H i 1 z‖^2 ∂ν
  let J (i : Fin 2) : ℝ := 2*nativeHoferCRTangentialForcingBudget p ε M N L H i+
    2*(K:ℝ)^2*(∫ z in ball p ε,‖H i 0 z‖^2 ∂ν)
  let B (i : Fin 2) : ℝ := max 0 (32*((Mχ:ℝ)^2*J i+L₁*E i))
  refine ⟨ε,hε,hBU,γ,hγ,hγ',H,B,fun _=>le_max_left ..,hH,hTest,?_⟩
  intro h hh hs' i
  obtain ⟨hEquation,hQuotient,_hForce,hSource⟩ := hUniform h hh hs' i
  let q := nativeHoferCRVectorDifference (Q i) domainT h
  let D := fun j=>nativeHoferCRVectorDifference (H i j) domainT h
  let G := nativeHoferCRWeakDifferenceSource A (F i) (H i 0) domainT h
  have hD (j : Fin 2) : MemLp (D j) 2 (Measure.restrict ν (ball p (ε/4))) := by
    fin_cases j
    · exact hEquation.s_mem
    · exact hEquation.t_mem
  have hW (j : Fin 2) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hφS : tsupport φ⊆ball p (ε/4)) :
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p (ε/4))) q (D j) φ (nativeHoferCRWeakAxis j) := by
    fin_cases j
    · exact (hEquation.tests φ hφ hφS).1
    · exact (hEquation.tests φ hφ hφS).2
  have hE := native_hofer_CR_actual_weak_first_order_cutoff_limit p (ε/4) (ε/8) (by linarith)
    A q D G a b c d hTm hA (fun z hz=>hNear z (hTn hz)) χ hc hχS
    hEquation.quotient_mem hD hEquation.source_mem hW hEquation.equation_ae
  have hPlate := native_hofer_CR_true_weak_Hessian_quantitative_plateau a b c d A χ q (D 0) (D 1) G
    hE (ball p γ) isOpen_ball hsR hχOne Mχ Ms Mt MA hB
  have hμ' : μ≤Measure.restrict ν (ball p (ε/4)) := Measure.restrict_mono_set ν
    ((native_hofer_CR_rectangle_subset_closed a b c d).trans (hTm.trans (ball_subset_ball (by linarith))))
  have hQuotient' : (∫ z,‖q z‖^2 ∂μ)≤E i :=
    (integral_mono_measure hμ' (ae_of_all _ (fun _=>sq_nonneg _))
      (MemLp.integrable_norm_pow (p:=2) hEquation.quotient_mem (by decide))).trans hQuotient
  have hSource' : (∫ z,‖G z‖^2 ∂μ)≤J i :=
    (integral_mono_measure hμ' (ae_of_all _ (fun _=>sq_nonneg _))
      (MemLp.integrable_norm_pow (p:=2) hEquation.source_mem (by decide))).trans hSource
  refine ⟨fun j=>(hD j).mono_measure (Measure.restrict_mono_set ν (ball_subset_ball (by linarith))),?_⟩
  refine hPlate.trans (le_trans ?_ (le_max_right ..))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (mul_le_mul_of_nonneg_left hSource' (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hQuotient' (sq_nonneg _))

#print axioms native_hofer_CR_fixed_compact_cutoff_operator_bounds
#print axioms actual_native_hofer_reflected_weak_tangential_derivative_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
