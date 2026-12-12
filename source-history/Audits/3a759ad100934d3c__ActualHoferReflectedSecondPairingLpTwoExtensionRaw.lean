import CannasHarness.Chapter11HoferNativeReflectedCRLpTwoExtension

/-! The literal mixed derivative of the first actual target coordinate
on a real product Lebesgue rectangle is obtained by applying the
actual Lp(2) extension to every C¹ test supported in the inner ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15200000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace ActualHoferReflectedSecondPairingLpTwoExtensionRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P

theorem scalar_real_Lp_two_extension_matches_actual_mixed_pairing
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    ∃ a b c d ε A : ℝ,0<ε∧0≤A∧
      ball p ε⊆Ioo a b×ˢIoo c d∧Icc a b×ˢIcc c d⊆U∧
      let μ := ((volume : Measure ℝ).prod volume).restrict (Ioc a b×ˢIoc c d)
      ∃ (L : Lp ℝ (2:ℝ≥0∞) μ→L[ℝ]ℝ),‖L‖≤A∧
        ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          ∃ hφ : MemLp φ (2:ℝ≥0∞) μ,
            L (hφ.toLp φ)=-(∫ z in (Ioc a b×ˢIoc c d),
              (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS).1.1 * fderiv ℝ φ z domainT
                ∂((volume : Measure ℝ).prod volume)) := by
  obtain ⟨a,b,c,d,ε,hS,hε,hR,hE⟩ :=
    actual_native_hofer_reflected_CR_local_second_pairing_Lp_two_extension C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  obtain ⟨A,hA,hB⟩ := hE domainS
  let ℓ : W→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P P)
  have hℓ : ‖ℓ‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.1.1‖≤1*‖x‖
    rw [one_mul]
    exact (le_max_left ‖x.1.1‖ ‖x.1.2‖).trans (le_max_left ‖x.1‖ ‖x.2‖)
  have hProjection (x : W) : ℓ x=x.1.1 := rfl
  obtain ⟨K,L,hK,hNorm,_hExt,hVal⟩ := hB ℓ hℓ domainT (Or.inr rfl)
  refine ⟨a,b,c,d,ε,A,hε,hA,hS,hR,L,hNorm.trans_le hK,?_⟩
  intro φ hφ hφS
  let x : nativeHoferCRLocalScalarTests (ball p ε) := ⟨φ,hφ,hφS⟩
  let hm := native_hofer_CR_local_test_memLp_two a b c d hS x
  refine ⟨hm,?_⟩
  have h := hVal x
  change L (hm.toLp φ)=nativeHoferCRSecondDistributionPairing (nativeHoferEvenOddExtension v)
    ℓ domainS domainT φ a b c d at h
  simpa only [nativeHoferCRSecondDistributionPairing,nativeHoferCRRectMeasure,
    nativeHoferCRTestRectangle,hProjection] using h
#print axioms scalar_real_Lp_two_extension_matches_actual_mixed_pairing
end ActualHoferReflectedSecondPairingLpTwoExtensionRaw
