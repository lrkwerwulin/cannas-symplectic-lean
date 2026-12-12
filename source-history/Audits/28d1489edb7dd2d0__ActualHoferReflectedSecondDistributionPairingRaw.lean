import CannasHarness.Chapter11HoferNativeCRLocalDistributionPlateau

/-! Literal first-target-coordinate mixed derivative tested against
every actual compactly supported C¹ test on one inner ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology
namespace ActualHoferReflectedSecondDistributionPairingRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P

theorem first_component_mixed_distribution_pairing_bound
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
      ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
        |-(∫ z in (Ioc a b×ˢIoc c d),
          (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS).1.1 * fderiv ℝ φ z domainT
            ∂((volume : Measure ℝ).prod volume))|≤
          A*Real.sqrt (∫ z in (Ioc a b×ˢIoc c d),φ z^2 ∂((volume : Measure ℝ).prod volume)) := by
  obtain ⟨a,b,c,d,ε,hε,hInner,hRect,hPair⟩ :=
    actual_native_hofer_reflected_CR_local_distribution_L2_test_bound C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  obtain ⟨A,hA,hBound⟩ := hPair domainS
  let ℓ : W→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P P)
  have hℓ : ‖ℓ‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.1.1‖≤1*‖x‖
    rw [one_mul]
    exact (le_max_left ‖x.1.1‖ ‖x.1.2‖).trans (le_max_left ‖x.1‖ ‖x.2‖)
  have hProjection (x : W) : ℓ x=x.1.1 := rfl
  refine ⟨a,b,c,d,ε,A,hε,hA,hInner,hRect,?_⟩
  intro φ hφ hφS
  simpa only [nativeHoferCRSecondDistributionPairing,Real.norm_eq_abs,
    nativeHoferCRRectMeasure,nativeHoferCRTestRectangle,hProjection] using
      hBound ℓ hℓ domainT (Or.inr rfl) φ hφ hφS
#print axioms first_component_mixed_distribution_pairing_bound
end ActualHoferReflectedSecondDistributionPairingRaw
