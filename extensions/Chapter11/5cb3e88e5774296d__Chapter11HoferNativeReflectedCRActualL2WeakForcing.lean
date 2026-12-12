import CannasHarness.Chapter11HoferNativeCRLocalWeakForcingTools

/-! On a single actual ball the genuine reflected C¹ CR solution
has a mixed-symmetric tested Hessian and bounds on the actual
two-branch forcing G[j](∂ₛ f). The spatial first partial satisfies
its own inhomogeneous first-order equation in C² tests. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 830000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_reflected_CR_same_ball_weak_mixed_and_L2_forcing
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
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let Q := nativeHoferCRWeakFirst f
    let F (j : Fin 2) (z : P) :=
      nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis j) z (Q 0 z)
    ∃ ε>0,ball p ε⊆U ∧
      let μ := Measure.restrict ν (ball p ε)
      ∃ H : Fin 2→Fin 2→P→W,
        (∀ i,MemLp (Q i) 2 μ) ∧
        (∀ i j,MemLp (H i j) 2 μ) ∧
        (∀ j,MemLp (F j) 2 μ) ∧
        (∀ j,MemLp (fun z=>H 1 j z-A z (H 0 j z)) 2 μ) ∧
        MemLp (fun z=>H 0 1 z-A z (H 0 0 z)) 2 μ ∧
        (∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity μ f (Q i) φ (nativeHoferCRWeakAxis i)) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        (∀ (j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          Integrable (fun z=>φ z • (H 1 j z-A z (H 0 j z))) μ ∧
          Integrable (fun z=>φ z • F j z) μ ∧
          (∫ z,φ z • (H 1 j z-A z (H 0 j z)) ∂μ)=∫ z,φ z • F j z ∂μ) ∧
        ∀ (φ : P→ℝ),ContDiff ℝ 2 φ→tsupport φ⊆ball p ε→
          (∫ z,φ z • H 0 1 z ∂μ)=(∫ z,φ z • H 1 0 z ∂μ) ∧
          Integrable (fun z=>φ z • (H 0 1 z-A z (H 0 0 z))) μ ∧
          Integrable (fun z=>φ z • F 0 z) μ ∧
          (∫ z,φ z • (H 0 1 z-A z (H 0 0 z)) ∂μ)=∫ z,φ z • F 0 z ∂μ := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
  let Q := nativeHoferCRWeakFirst f
  let L := nativeHoferReflectionLeftBranch C f
  let R := nativeHoferReflectionRightBranch C f
  let F (j : Fin 2) (z : P) :=
    nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis j) z (Q 0 z)
  obtain ⟨ε₀,hε₀,hεU,H,hH₀,hT₀,hCR₀⟩ :=
    actual_native_hofer_reflected_CR_weak_differentiated_on_one_ball C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  obtain ⟨ε₁,hε₁,_hε₁U,hReady⟩ :=
    actual_native_hofer_reflected_CR_explicit_vector_weak_two_on_one_ball C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  have hBr := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨ρ,hρ,K,_hρU,hLip,hJ⟩ := hBr.commonLocalBound p hp
  let ε := min ε₀ (min ε₁ ρ)
  have hε : 0<ε := lt_min hε₀ (lt_min hε₁ hρ)
  have hE₀ : ball p ε⊆ball p ε₀ := ball_subset_ball (min_le_left ..)
  have hE₁ : ball p ε⊆ball p ε₁ := ball_subset_ball ((min_le_right _ _).trans (min_le_left ε₁ ρ))
  have hEρ : ball p ε⊆ball p ρ := ball_subset_ball ((min_le_right _ _).trans (min_le_right ε₁ ρ))
  have hUε := hE₀.trans hεU
  let μ := Measure.restrict ν (ball p ε)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hQ (i : Fin 2) : MemLp (Q i) 2 μ :=
    (hReady.first_memLp i).mono_measure (Measure.restrict_mono_set ν hE₁)
  have hH (i j : Fin 2) : MemLp (H i j) 2 μ :=
    (hH₀ i j).mono_measure (Measure.restrict_mono_set ν hE₀)
  have hFirst (i : Fin 2) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆ball p ε) :
      NativeHoferCRWeakVectorTestIdentity μ f (Q i) φ (nativeHoferCRWeakAxis i) :=
    native_hofer_CR_weak_test_nested_restriction ν hE₁ f (Q i) φ _ hS (hReady.first_tests i φ hφ (hS.trans hE₁))
  have hSecond (i j : Fin 2) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆ball p ε) :
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j) :=
    native_hofer_CR_weak_test_nested_restriction ν hE₀ (Q i) (H i j) φ _ hS (hT₀ i j φ hφ (hS.trans hE₀))
  have hA : AEStronglyMeasurable A μ := (hBr.continuous.mono hUε).aestronglyMeasurable measurableSet_ball
  have hAB : ∀ᵐ z ∂μ,‖A z‖≤‖A p‖+(K:ℝ)*ρ := by
    filter_upwards [ae_restrict_mem (μ:=ν) measurableSet_ball] with z hz
    have hpR : p∈ball p ρ := mem_ball_self hρ
    have hd : dist (A z) (A p)≤(K:ℝ)*dist z p := hLip.dist_le_mul z (hEρ hz) p hpR
    have hd' : ‖A z-A p‖≤(K:ℝ)*ρ := by
      rw [dist_eq_norm] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (mem_ball.mp (hEρ hz)).le K.coe_nonneg)
    calc
      ‖A z‖=‖(A z-A p)+A p‖ := by rw [sub_add_cancel]
      _≤‖A z-A p‖+‖A p‖ := norm_add_le _ _
      _≤_ := by linarith
  have hAH (j : Fin 2) : MemLp (fun z=>A z (H 0 j z)) 2 μ :=
    native_hofer_CR_bounded_operator_memLp_two μ A (H 0 j) (hH 0 j) hA _ hAB
  have hJets (z : P) (hz : z∈ball p ε) : ‖fderiv ℝ L z‖≤(K:ℝ) ∧ ‖fderiv ℝ R z‖≤(K:ℝ) := by
    let h := hJ z (hEρ hz)
    exact ⟨h.1,h.2.1⟩
  have hFL (j : Fin 2) : MemLp (F j) 2 μ :=
    native_hofer_CR_piecewise_partial_bounded_memLp_two ν p ε (K:ℝ) L R
      (hBr.leftC1.mono hUε) (hBr.rightC1.mono hUε) hJets (Q 0) (hQ 0) (nativeHoferCRWeakAxis j)
  have hSummed (j : Fin 2) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆ball p ε) :
      (∫ z,φ z • H 1 j z ∂μ)=∫ z,φ z • (A z (H 0 j z)+F j z) ∂μ :=
    (native_hofer_CR_compact_test_integral_nested ν hE₀ φ hS (H 1 j)).trans
      ((hCR₀ j φ hφ (hS.trans hE₀)).2.trans
        (native_hofer_CR_compact_test_integral_nested ν hE₀ φ hS
          (fun z=>A z (H 0 j z)+F j z)).symm)
  refine ⟨ε,hε,hUε,H,hQ,hH,hFL,fun j=>(hH 1 j).sub (hAH j),(hH 0 1).sub (hAH 0),hFirst,hSecond,?_,?_⟩
  · intro j φ hφ hS
    have hc : HasCompactSupport φ :=
      (isCompact_closedBall p ε).of_isClosed_subset (isClosed_tsupport φ) (hS.trans ball_subset_closedBall)
    exact native_hofer_CR_L2_tested_residual_of_sum μ (H 1 j) (fun z=>A z (H 0 j z)) (F j)
      (hH 1 j) (hAH j) (hFL j) φ hφ.continuous hc (hSummed j φ hφ hS)
  · intro φ hφ hS
    have hc : HasCompactSupport φ :=
      (isCompact_closedBall p ε).of_isClosed_subset (isClosed_tsupport φ) (hS.trans ball_subset_closedBall)
    have hMix := (native_hofer_CR_same_weak_Hessian_mixed_test_symmetry μ f H (ball p ε)
      hFirst hSecond φ hφ hS 0 1).2.2
    exact ⟨hMix,native_hofer_CR_L2_tested_residual_of_sum μ (H 0 1) (fun z=>A z (H 0 0 z)) (F 0)
      (hH 0 1) (hAH 0) (hFL 0) φ hφ.continuous hc
      (hMix.trans (hSummed 0 φ (hφ.of_le (by norm_num)) hS))⟩

#print axioms actual_native_hofer_reflected_CR_same_ball_weak_mixed_and_L2_forcing
end CannasHarness.Smooth.Ch11HoferNativeBoundary
