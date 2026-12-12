import CannasHarness.Chapter11HoferNativeCRFixedCutoffActualHessian

/-! Identify the equation for the already constructed H. The genuine
weak product uses equal coefficient traces, not equal derivatives.
Two actual C²-test separations identify mixed entries and the residual
on the exact same fixed ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1340000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_fixed_branch_actual_same_Hessian_equations
    (p : P) (ε : ℝ) (hε : 0<ε) (hp₀ : p.1=0)
    (A L R : P→O) (f : P→W) (H : Fin 2→Fin 2→P→W) (K B : NNReal)
    (hA : ContinuousOn A (ball p ε)) (hN : ∀ z∈ball p ε,‖A z‖≤(B:ℝ))
    (hL : ContDiffOn ℝ 1 L (ball p ε)) (hR : ContDiffOn ℝ 1 R (ball p ε))
    (hLeft : ∀ z∈ball p ε,z.1≤0→A z=L z) (hRight : ∀ z∈ball p ε,0≤z.1→A z=R z)
    (hJ : ∀ z∈ball p ε,‖fderiv ℝ L z‖≤(K:ℝ) ∧ ‖fderiv ℝ R z‖≤(K:ℝ))
    (hCR : ∀ z∈ball p ε,fderiv ℝ f z domainT=A z (fderiv ℝ f z domainS)) :
    let μ := Measure.restrict ν (ball p ε)
    let Q := nativeHoferCRWeakFirst f
    let F := fun (j : Fin 2) z=>nativeHoferCRPiecewisePartial L R (nativeHoferCRWeakAxis j) z (Q 0 z)
    (∀ i,MemLp (Q i) 2 μ)→(∀ i j,MemLp (H i j) 2 μ)→
    (∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ f (Q i) φ (nativeHoferCRWeakAxis i))→
    (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j))→
    (∀ j,MemLp (F j) 2 μ) ∧
    ∀ᵐ z ∂μ,H 0 1 z=H 1 0 z ∧
      (∀ j,H 1 j z-A z (H 0 j z)=F j z) ∧ (∀ i,H i 1 z-A z (H i 0 z)=F i z) := by
  dsimp only
  intro hQ hH hFirst hSecond
  let μ := Measure.restrict ν (ball p ε)
  let Q := nativeHoferCRWeakFirst f
  let F (j : Fin 2) (z : P) := nativeHoferCRPiecewisePartial L R (nativeHoferCRWeakAxis j) z (Q 0 z)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hFL (j : Fin 2) : MemLp (F j) 2 μ :=
    native_hofer_CR_piecewise_partial_bounded_memLp_two ν p ε K L R hL hR hJ (Q 0) (hQ 0) (nativeHoferCRWeakAxis j)
  have hAB : ∀ᵐ z ∂μ,‖A z‖≤(B:ℝ) :=
    (ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=ε))).mono (fun z hz=>hN z hz)
  have hAH (j : Fin 2) : MemLp (fun z=>A z (H 0 j z)) 2 μ :=
    native_hofer_CR_bounded_operator_memLp_two μ A (H 0 j) (hH 0 j)
      (hA.aestronglyMeasurable measurableSet_ball) B hAB
  have hTested (j : Fin 2) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆ball p ε) :
      (∫ z,φ z • H 1 j z ∂μ)=∫ z,φ z • (A z (H 0 j z)+F j z) ∂μ := by
    let e := nativeHoferCRWeakAxis j
    have hP := native_hofer_CR_matching_branches_weak_product_on_ball p ε (K:ℝ) hε hp₀ K.2
      A L R hL hR hLeft hRight hJ (Q 0) (H 0 j) e (hQ 0) (hH 0 j)
      (hSecond 0 j) φ hφ hS
    have he : (fun z=>fderiv ℝ φ z e • Q 1 z)=ᵐ[μ]fun z=>fderiv ℝ φ z e • A z (Q 0 z) := by
      filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=ε))] with z hz
      exact congrArg (fun w : W=>fderiv ℝ φ z e • w) (hCR z hz)
    exact (hSecond 1 j φ hφ hS).2.2.trans
      ((congrArg Neg.neg (integral_congr_ae he)).trans hP.2.2.symm)
  have hEq (j : Fin 2) : (fun z=>H 1 j z-A z (H 0 j z))=ᵐ[μ]F j := by
    apply native_hofer_CR_same_ball_L2_vector_C2_tests_detect_ae_eq p ε _ (F j)
      ((hH 1 j).sub (hAH j)) (hFL j)
    intro φ hφ hS
    have hk : HasCompactSupport φ :=
      (isCompact_closedBall p ε).of_isClosed_subset (isClosed_tsupport φ) (hS.trans ball_subset_closedBall)
    exact (native_hofer_CR_L2_tested_residual_of_sum μ (H 1 j) (fun z=>A z (H 0 j z)) (F j)
      (hH 1 j) (hAH j) (hFL j) φ hφ.continuous hk (hTested j φ (hφ.of_le (by norm_num)) hS)).2.2
  have hMix : H 0 1=ᵐ[μ]H 1 0 :=
    native_hofer_CR_same_ball_L2_vector_C2_tests_detect_ae_eq p ε (H 0 1) (H 1 0)
      (hH 0 1) (hH 1 0) (fun φ hφ hS=>
        (native_hofer_CR_same_weak_Hessian_mixed_test_symmetry μ f H (ball p ε)
          hFirst hSecond φ hφ hS 0 1).2.2)
  refine ⟨hFL,?_⟩
  filter_upwards [hMix,ae_all_iff.mpr hEq] with z hm he
  refine ⟨hm,he,fun i=>?_⟩
  fin_cases i
  · change H 0 1 z-A z (H 0 0 z)=F 0 z
    rw [hm]
    exact he 0
  · change H 1 1 z-A z (H 1 0 z)=F 1 z
    rw [←hm]
    exact he 1

#print axioms native_hofer_CR_fixed_branch_actual_same_Hessian_equations
end CannasHarness.Smooth.Ch11HoferNativeBoundary
