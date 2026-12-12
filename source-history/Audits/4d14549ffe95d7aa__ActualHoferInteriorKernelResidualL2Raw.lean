import CannasHarness.Chapter11HoferNativeReflectedCRActualInteriorKernelL2

/-! Literal replay on the physical ball for both first partials.
The coefficient in the error is really A(x), and the only
forcing removed is the convolution of the original branch jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15800000
set_option synthInstance.maxHeartbeats 810000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace ActualHoferInteriorKernelResidualL2Raw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_both_inner_kernel_commutators_L2_with_kernel_mass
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
    let E : Fin 2→P := ![(1,0),(0,1)]
    let J : O := nativeHoferTargetConjugation
    let Q (i : Fin 2) := fun z=>fderiv ℝ f z (E i)
    let F (i : Fin 2) := fun z=>
      (if z.1≤0 then fderiv ℝ (fun y=>C (f y)) z (E i)
       else fderiv ℝ (fun y=>nativeHoferReflectedCoefficient (C (J (f y)))) z (E i)) (Q 0 z)
    ∃ ε>0,ball p ε⊆U ∧
      let μ := Measure.restrict ν (ball p ε)
      ∃ (H : Fin 2→Fin 2→P→W) (K : NNReal),
        (∀ i j,MemLp (H i j) 2 μ) ∧
        ∀ (η : P→ℝ),ContDiff ℝ ∞ η→∀ ρ≥0,tsupport η⊆closedBall (0:P) ρ→
          let S (i : Fin 2) := nativeHoferCRLocalSmoothKernel p ε (Q i) η
          let R (i : Fin 2) (x : P) :=
            fderiv ℝ (S i) x ((0,1):P)-A x (fderiv ℝ (S i) x ((1,0):P))-
              nativeHoferCRLocalSmoothKernel p ε (F i) η x
          ∀ i,MemLp (R i) 2 (Measure.restrict ν (ball p (ε-ρ))) ∧
            Real.sqrt (∫ x in ball p (ε-ρ),‖R i x‖^2 ∂ν)≤
              ((K:ℝ)*ρ)*(∫ y,‖η y‖ ∂ν)*Real.sqrt (∫ y,‖H i 0 y‖^2 ∂μ) := by
  obtain ⟨ε,hε,hUε,H,K,_hLip,_hQ,hH,_hFL,_hT,hL2⟩ :=
    actual_native_hofer_reflected_CR_same_ball_kernel_residual_L2 C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨ε,hε,hUε,H,K,hH,?_⟩
  intro η hη ρ hρ hηS
  dsimp only
  intro i
  have h := hL2 η hη ρ hρ hηS i
  exact ⟨h.1,h.2.2⟩

#print axioms actual_both_inner_kernel_commutators_L2_with_kernel_mass
end ActualHoferInteriorKernelResidualL2Raw
