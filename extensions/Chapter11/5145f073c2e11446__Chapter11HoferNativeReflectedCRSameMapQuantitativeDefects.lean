import CannasHarness.Chapter11HoferNativeCRSameMapForcedCutoff

/-! Genuine near-axis single-map CR defects and one inhomogeneous
cutoff energy estimate. Keep the exact reflected coefficient,
its actual branch forcing, one weak Hessian and one f_n. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18200000
set_option synthInstance.maxHeartbeats 980000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

structure NativeHoferCRReflectedSameMapL2Control
    (M : NativeHoferCRMollifierSequence) (p : P) (ε : ℝ) (A : P→O)
    (f : P→W) (H : Fin 2→Fin 2→P→W) (F : Fin 2→P→W) (K : NNReal) : Prop where
  lip : LipschitzOnWith K A (ball p ε)
  near : ∀ z∈ball p ε,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)
  approximation : NativeHoferCRSameSmoothedMapStrongTwo M p ε (ε/2) f H
  source_strong : ∀ i,NativeHoferCRLocalStrongL2 (ball p (ε/2))
    (fun n=>nativeHoferCRLocalSmoothKernel p ε (F i) (M.kernel n)) (F i)
  source_bound : ∀ n i,NativeHoferCRLocalSquareBound (ball p (ε/2))
    (nativeHoferCRLocalSmoothKernel p ε (F i) (M.kernel n)) (∫ y in ball p ε,‖F i y‖^2 ∂ν)
  tail : ∀ᶠ n in atTop,
    let η := M.kernel n
    let u := nativeHoferCRLocalSmoothKernel p ε f η
    NativeHoferCRSameMapDefectBounds p ε (ε/2) A f H F K η (M.radius n) ∧
    ∀ (a b c d : ℝ),nativeHoferCRClosedRectangle a b c d⊆ball p (ε/2)→
      ∀ (χ : P→ℝ),ContDiff ℝ 1 χ→tsupport χ⊆Ioo a b×ˢIoo c d→
        NativeHoferCRInhomogeneousCutoffBound A u
          (nativeHoferCRLocalKernelCommutator p ε A (nativeHoferCRWeakFirst f 0) η) χ a b c d ∧
        ∀ i,NativeHoferCRInhomogeneousCutoffBound A (nativeHoferCRWeakFirst u i)
          (fun z=>nativeHoferCRLocalSmoothKernel p ε (F i) η z+
            nativeHoferCRLocalKernelCommutator p ε A (H i 0) η z) χ a b c d

theorem actual_native_hofer_reflected_same_map_quantitative_CR_defects
    (M : NativeHoferCRMollifierSequence)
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
    let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
    let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
      (nativeHoferCRWeakAxis i) z (nativeHoferCRWeakFirst f 0 z)
    ∃ ε>0,ball p ε⊆U ∧ ∃ (H : Fin 2→Fin 2→P→W) (K : NNReal),
      NativeHoferCRReflectedSameMapL2Control M p ε A f H F K := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
  let Q := nativeHoferCRWeakFirst f
  let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z (Q 0 z)
  obtain ⟨ε₀,hε₀,hB₀,H,hQ₀,hH₀,hF₀,hL₀,_h01,h1₀,h2₀,hResid,hSym⟩ :=
    actual_native_hofer_reflected_CR_same_ball_weak_mixed_and_L2_forcing
      C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let μ₀ := Measure.restrict ν (ball p ε₀)
  have hmixed : H 0 1=ᵐ[μ₀]H 1 0 :=
    native_hofer_CR_same_ball_L2_vector_C2_tests_detect_ae_eq p ε₀ (H 0 1) (H 1 0)
      (hH₀ 0 1) (hH₀ 1 0) (fun φ hφ hS=>(hSym φ hφ hS).1)
  have hAEt (i : Fin 2) : (fun z=>H 1 i z-A z (H 0 i z))=ᵐ[μ₀]F i :=
    native_hofer_CR_same_ball_L2_vector_C2_tests_detect_ae_eq p ε₀ _ (F i) (hL₀ i) (hF₀ i)
      (fun φ hφ hS=>(hResid i φ (hφ.of_le (by norm_num)) hS).2.2)
  have hAE₀ (i : Fin 2) : ∀ᵐ z ∂μ₀,H i 1 z-A z (H i 0 z)=F i z := by
    filter_upwards [hmixed,hAEt i] with z hm hz
    fin_cases i
    · change H 0 1 z-A z (H 0 0 z)=F 0 z
      rw [hm]
      exact hz
    · change H 1 1 z-A z (H 1 0 z)=F 1 z
      rw [←hm]
      exact hz
  have hL := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨σ,hσ,K,_hBU,hLip,_hJets⟩ := hL.commonLocalBound p hp
  obtain ⟨τ,hτ,_hTauU,hNear,_hRect⟩ :=
    actual_native_hofer_reflected_coefficient_near_axis_test_L2 C v hU hC hStd hTrace hF hIm p hp hp₀
  let ε := min ε₀ (min σ τ)
  have hε : 0<ε := lt_min hε₀ (lt_min hσ hτ)
  have hSub₀ : ball p ε⊆ball p ε₀ := ball_subset_ball (min_le_left ..)
  have hSubσ : ball p ε⊆ball p σ := ball_subset_ball ((min_le_right _ _).trans (min_le_left σ τ))
  have hSubτ : ball p ε⊆ball p τ := ball_subset_ball ((min_le_right _ _).trans (min_le_right σ τ))
  have hUε := hSub₀.trans hB₀
  let μ := Measure.restrict ν (ball p ε)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hMeas : AEStronglyMeasurable f μ :=
    (hF.continuousOn.mono hUε).aestronglyMeasurable measurableSet_ball
  have hBound : ∀ᵐ x ∂μ,‖f x‖≤r := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=ε))] with x hx
    exact (show ‖f x‖<r by simpa only [mem_ball,dist_eq_norm,sub_zero] using hIm (hUε hx)).le
  have hf : MemLp f 2 μ := MemLp.of_bound hMeas r hBound
  have hm := Measure.restrict_mono_set ν hSub₀
  have hQ (i : Fin 2) : MemLp (Q i) 2 μ := (hQ₀ i).mono_measure hm
  have hH (i j : Fin 2) : MemLp (H i j) 2 μ := (hH₀ i j).mono_measure hm
  have hLF (i : Fin 2) : MemLp (F i) 2 μ := (hF₀ i).mono_measure hm
  have h1 (i : Fin 2) (φ : P→ℝ) (hc : ContDiff ℝ 1 φ) (hs : tsupport φ⊆ball p ε) :
      NativeHoferCRWeakVectorTestIdentity μ f (Q i) φ (nativeHoferCRWeakAxis i) :=
    native_hofer_CR_weak_test_nested_restriction ν hSub₀ f (Q i) φ _ hs (h1₀ i φ hc (hs.trans hSub₀))
  have h2 (i j : Fin 2) (φ : P→ℝ) (hc : ContDiff ℝ 1 φ) (hs : tsupport φ⊆ball p ε) :
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j) :=
    native_hofer_CR_weak_test_nested_restriction ν hSub₀ (Q i) (H i j) φ _ hs (h2₀ i j φ hc (hs.trans hSub₀))
  have hAE (i : Fin 2) : ∀ᵐ z ∂μ,H i 1 z-A z (H i 0 z)=F i z :=
    (hAE₀ i).filter_mono (ae_mono hm)
  have hBase : ∀ᵐ z ∂μ,Q 1 z-A z (Q 0 z)=(0:W) := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=ε))] with z hz
    exact sub_eq_zero.mpr (hCR z (hUε hz))
  have hl : LipschitzOnWith K A (ball p ε) := hLip.mono hSubσ
  have hN : ∀ z∈ball p ε,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ) :=
    fun z hz=>hNear z (hSubτ hz)
  have hδ : ε/2<ε := by linarith
  have hi : ball p (ε/2)⊆ball p ε := ball_subset_ball hδ.le
  have hApp := native_hofer_CR_same_smoothed_map_strong_two M p ε (ε/2) hδ f H hf hQ hH h1 h2
  refine ⟨ε,hε,hUε,H,K,hl,hN,hApp,
    fun i=>native_hofer_CR_restricted_kernel_strong_L2_on_subball M p ε (ε/2) hδ.le (F i) (hLF i),
    fun n i=>native_hofer_CR_unit_kernel_sources_square_bound M n p ε (ε/2) (F i) (hLF i),?_⟩
  have hR : ∀ᶠ n in atTop,M.radius n<ε-ε/2 :=
    (tendsto_order.mp M.radius_decay).2 _ (sub_pos.mpr hδ)
  filter_upwards [hR] with n hn
  let η := M.kernel n
  have hD := native_hofer_CR_actual_same_smoothed_map_defect_bounds p ε (ε/2) A hl f H F
    η (M.smooth n) (M.radius n) (M.radius_pos n).le
    ((M.support_bound n).trans ball_subset_closedBall) (by linarith)
    hf hQ hH hLF h1 h2 hBase hAE
  exact ⟨hD,fun a b c d hRect χ hc hs=>
    native_hofer_CR_same_map_base_and_jet_cutoff_energy p ε (ε/2) A f H F η hD (hApp.smooth n)
      a b c d hRect (hl.continuousOn.mono hi) (fun z hz=>hN z (hi hz)) χ hc hs⟩

#print axioms actual_native_hofer_reflected_same_map_quantitative_CR_defects
end CannasHarness.Smooth.Ch11HoferNativeBoundary
