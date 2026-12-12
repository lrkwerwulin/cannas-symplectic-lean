import CannasHarness.Chapter11HoferNativeReflectedCRActualL2ResidualAE

/-! Literal same-ball replay of both inhomogeneous equations,
written with the true coordinate derivative of the original
reflected C¹ curve and both explicit branch jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15400000
set_option synthInstance.maxHeartbeats 760000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace ActualHoferReflectedCRBothL2ResidualsAERaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

theorem actual_same_ball_both_reflected_weak_first_partials_ae_system
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z ((0,1):P)=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z ((1,0):P)))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let K : O := nativeHoferTargetConjugation
    let E : Fin 2→P := ![(1,0),(0,1)]
    let Q := fun (i : Fin 2) z=>fderiv ℝ f z (E i)
    let F := fun (j : Fin 2) (z : P)=>
      (if z.1≤0 then fderiv ℝ (fun x=>C (f x)) z (E j)
       else fderiv ℝ (fun x=>nativeHoferReflectedCoefficient (C (K (f x)))) z (E j))
        (fderiv ℝ f z ((1,0):P))
    ∃ ε>0,ball p ε⊆U ∧
      let μ := Measure.restrict ((volume : Measure ℝ).prod volume) (ball p ε)
      ∃ H : Fin 2→Fin 2→P→W,
        (∀ j,MemLp (F j) 2 μ) ∧ (∀ i j,MemLp (H i j) 2 μ) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          Integrable (fun z=>φ z • H i j z) μ ∧
          Integrable (fun z=>fderiv ℝ φ z (E j) • Q i z) μ ∧
          (∫ z,φ z • H i j z ∂μ)=-(∫ z,fderiv ℝ φ z (E j) • Q i z ∂μ)) ∧
        ∀ᵐ z ∂μ,H 0 1 z=H 1 0 z ∧
          H 0 1 z-A z (H 0 0 z)=F 0 z ∧ H 1 1 z-A z (H 1 0 z)=F 1 z := by
  obtain ⟨ε,hε,hUε,H,_hQ,hH,hFL,hT,hAE⟩ := actual_native_hofer_reflected_CR_same_ball_L2_residual_ae
    C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  exact ⟨ε,hε,hUε,H,hFL,hH,hT,hAE.mono fun _ h=>⟨h.1,h.2.2 0,h.2.2 1⟩⟩

#print axioms actual_same_ball_both_reflected_weak_first_partials_ae_system
end ActualHoferReflectedCRBothL2ResidualsAERaw
