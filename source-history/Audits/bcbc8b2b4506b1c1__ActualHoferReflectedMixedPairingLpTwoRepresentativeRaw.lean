import CannasHarness.Chapter11HoferNativeReflectedCRLpTwoRepresentative

/-! The literal first-target-coordinate mixed derivative of the
actual reflected curve has a real measurable L² representative
against every genuine compact C¹ test on the actual inner ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15100000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal InnerProductSpace
namespace ActualHoferReflectedMixedPairingLpTwoRepresentativeRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P

theorem first_coordinate_actual_mixed_pairing_has_real_Lp_two_representative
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
      let R := Ioc a b×ˢIoc c d
      let ν := (volume : Measure ℝ).prod volume
      ∃ (g : P→ℝ),MemLp g (2:ℝ≥0∞) (ν.restrict R)∧
        Real.sqrt (∫ z in R,g z^2 ∂ν)≤A∧
        ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          Integrable (fun z=>g z*φ z) (ν.restrict R) ∧
            (∫ z in R,g z*φ z ∂ν)=-(∫ z in R,(fderiv ℝ (nativeHoferEvenOddExtension v) z domainS).1.1 *
              fderiv ℝ φ z domainT ∂ν) := by
  obtain ⟨a,b,c,d,ε,hε,hS,hR,hRep⟩ :=
    actual_native_hofer_reflected_CR_local_second_pairing_Lp_two_representative C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  obtain ⟨A,hA,hB⟩ := hRep domainS
  let ℓ : W→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P P)
  have hℓ : ‖ℓ‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.1.1‖≤1*‖x‖
    rw [one_mul]
    exact (le_max_left ‖x.1.1‖ ‖x.1.2‖).trans (le_max_left ‖x.1‖ ‖x.2‖)
  have hProjection (x : W) : ℓ x=x.1.1 := rfl
  obtain ⟨g,hN,hVal⟩ := hB ℓ hℓ domainT (Or.inr rfl)
  have hSquare := native_hofer_real_Lp_two_norm_toLp (nativeHoferCRRectMeasure a b c d) (g : P→ℝ) (Lp.memLp g)
  rw [Lp.toLp_coeFn] at hSquare
  refine ⟨a,b,c,d,ε,A,hε,hA,hS,hR,(g : P→ℝ),Lp.memLp g,hSquare.symm.trans_le hN,?_⟩
  intro φ hφ hφS
  let x : nativeHoferCRLocalScalarTests (ball p ε) := ⟨φ,hφ,hφS⟩
  refine ⟨(hVal x).1,?_⟩
  have h := (hVal x).2
  change (∫ z,g z*φ z ∂nativeHoferCRRectMeasure a b c d)=
    nativeHoferCRSecondDistributionPairing (nativeHoferEvenOddExtension v) ℓ domainS domainT φ a b c d at h
  simpa only [nativeHoferCRSecondDistributionPairing,nativeHoferCRRectMeasure,
    nativeHoferCRTestRectangle,hProjection] using h
#print axioms first_coordinate_actual_mixed_pairing_has_real_Lp_two_representative
end ActualHoferReflectedMixedPairingLpTwoRepresentativeRaw
