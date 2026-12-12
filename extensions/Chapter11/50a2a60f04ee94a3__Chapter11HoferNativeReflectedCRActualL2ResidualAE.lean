import CannasHarness.Chapter11HoferNativeCRVectorLocalTestSeparation

/-! Actual a.e. equations for the same verified reflected curve,
restricted same ball, and genuine vector Hessian. The weak first
partials Q_s and Q_t each satisfy their own first-order residual
with an L² two-branch forcing. No continuity of these weak jets
or elliptic regularity is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15700000
set_option synthInstance.maxHeartbeats 790000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_reflected_CR_same_ball_L2_residual_ae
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
        (∀ i,MemLp (Q i) 2 μ) ∧ (∀ i j,MemLp (H i j) 2 μ) ∧ (∀ j,MemLp (F j) 2 μ) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        ∀ᵐ z ∂μ,H 0 1 z=H 1 0 z ∧
          (∀ j,H 1 j z-A z (H 0 j z)=F j z) ∧
          (∀ i,H i 1 z-A z (H i 0 z)=F i z) := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
  let Q := nativeHoferCRWeakFirst f
  let F (j : Fin 2) (z : P) :=
    nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis j) z (Q 0 z)
  obtain ⟨ε,hε,hUε,H,hQ,hH,hFL,hR,_hRS,_hFirst,hT,hResidual,hSymm⟩ :=
    actual_native_hofer_reflected_CR_same_ball_weak_mixed_and_L2_forcing
      C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let μ := Measure.restrict ν (ball p ε)
  have hMix : H 0 1=ᵐ[μ]H 1 0 :=
    native_hofer_CR_same_ball_L2_vector_C2_tests_detect_ae_eq p ε (H 0 1) (H 1 0)
      (hH 0 1) (hH 1 0) (fun φ hφ hS=>(hSymm φ hφ hS).1)
  have hAE (j : Fin 2) : (fun z=>H 1 j z-A z (H 0 j z))=ᵐ[μ]F j :=
    native_hofer_CR_same_ball_L2_vector_C2_tests_detect_ae_eq p ε _ (F j)
      (hR j) (hFL j) (fun φ hφ hS=>(hResidual j φ (hφ.of_le (by norm_num)) hS).2.2)
  refine ⟨ε,hε,hUε,H,hQ,hH,hFL,hT,?_⟩
  filter_upwards [hMix,ae_all_iff.mpr hAE] with z hMixZ hAEZ
  refine ⟨hMixZ,hAEZ,fun i=>?_⟩
  fin_cases i
  · change H 0 1 z-A z (H 0 0 z)=F 0 z
    rw [hMixZ]
    exact hAEZ 0
  · change H 1 1 z-A z (H 1 0 z)=F 1 z
    rw [←hMixZ]
    exact hAEZ 1

#print axioms actual_native_hofer_reflected_CR_same_ball_L2_residual_ae
end CannasHarness.Smooth.Ch11HoferNativeBoundary
