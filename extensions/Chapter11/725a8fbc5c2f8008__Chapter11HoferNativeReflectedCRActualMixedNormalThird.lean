import CannasHarness.Chapter11HoferNativeCRMixedNormalTestC1

/-! The already constructed G_i0 is also the actual weak normal
derivative of H_i1. The original balls, H, G and energy budget are
preserved, without a pure-normal derivative claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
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

theorem actual_native_hofer_reflected_has_mixed_normal_third_weak_derivatives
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
      ∃ (H G : Fin 2→Fin 2→P→W) (B : Fin 2→ℝ),
        (∀ i,0≤B i) ∧
        (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        (∀ h : ℝ,h≠0→|h|<ε/4→∀ i,
          (∀ j,MemLp (nativeHoferCRVectorDifference (H i j) domainT h) 2 (Measure.restrict ν (ball p γ))) ∧
          (∫ z in ball p γ,‖nativeHoferCRVectorDifference (H i 0) domainT h z‖^2 ∂ν)+
            (∫ z in ball p γ,‖nativeHoferCRVectorDifference (H i 1) domainT h z‖^2 ∂ν)≤B i) ∧
        (∀ i j,MemLp (G i j) 2 (Measure.restrict ν (ball p γ)) ∧
          (∫ z in ball p γ,‖G i j z‖^2 ∂ν)≤4*B i ∧
          ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
            NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p γ)) (H i j) (G i j) φ domainT) ∧
        ∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
          NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p γ)) (H i 1) (G i 0) φ domainS := by
  dsimp only
  let f := nativeHoferEvenOddExtension v
  let Q := nativeHoferCRWeakFirst f
  obtain ⟨ε,hε,hBU,γ,hγ,hγε,H,G,B,hB,hH,hT,hD,hG⟩ :=
    actual_native_hofer_reflected_has_tangential_third_weak_derivatives C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let δ := ε/2
  let μ := Measure.restrict ν (ball p δ)
  have hγδ : γ<δ := by dsimp [δ]; linarith
  have hSub : ball p δ⊆ball p ε := ball_subset_ball (half_lt_self hε).le
  have hUC : closedBall p δ⊆U := (closedBall_subset_ball (half_lt_self hε)).trans hBU
  have hμ := Measure.restrict_mono_set ν hSub
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=δ)).ne
  have hQ (i : Fin 2) : MemLp (Q i) 2 μ := by
    have hc : ContinuousOn (Q i) (closedBall p δ) :=
      ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hUC).clm_apply continuousOn_const
    obtain ⟨L,hL⟩ := (isCompact_closedBall p δ).exists_bound_of_continuousOn (f:=Q i) hc
    apply MemLp.of_bound ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) L
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=δ))] with z hz
    exact hL z (ball_subset_closedBall hz)
  have hH' (i j : Fin 2) : MemLp (H i j) 2 μ := (hH i j).mono_measure hμ
  have hT' (i j : Fin 2) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hφS : tsupport φ⊆ball p δ) :
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j) :=
    native_hofer_CR_weak_test_nested_restriction ν hSub (Q i) (H i j) φ _ hφS
      (hT i j φ hφ (hφS.trans hSub))
  refine ⟨ε,hε,hBU,γ,hγ,hγε,H,G,B,hB,hH,hT,hD,hG,?_⟩
  intro i φ hc hs
  exact native_hofer_CR_actual_mixed_normal_weak_test_C1 p δ γ hγ hγδ (Q i) (H i)
    (hQ i) (hH' i) (hT' i) (G i 0) (hG i 0).2.2 φ hc hs

#print axioms actual_native_hofer_reflected_has_mixed_normal_third_weak_derivatives
end CannasHarness.Smooth.Ch11HoferNativeBoundary
