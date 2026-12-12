import CannasHarness.Chapter11HoferNativeReflectedCRActualInteriorKernel

/-! Literal true-coordinate replay of the interior weak derivative
convolution, original commutator, and integrated smaller-ball
bound for both first partials of the reflected curve. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 820000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace ActualHoferInteriorKernelAndCommutatorRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_both_weak_jets_smooth_interior_kernel_residual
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
    let J : O := nativeHoferTargetConjugation
    let E : Fin 2→P := ![(1,0),(0,1)]
    let Q (i : Fin 2) := fun z=>fderiv ℝ f z (E i)
    let F (i : Fin 2) := fun z=>
      (if z.1≤0 then fderiv ℝ (fun y=>C (f y)) z (E i)
       else fderiv ℝ (fun y=>nativeHoferReflectedCoefficient (C (J (f y)))) z (E i)) (Q 0 z)
    ∃ ε>0,ball p ε⊆U ∧
      let μ := Measure.restrict ν (ball p ε)
      ∃ (H : Fin 2→Fin 2→P→W) (M : NNReal),
        (∀ i j,MemLp (H i j) 2 μ) ∧
        ∀ (η : P→ℝ),ContDiff ℝ ∞ η→∀ ρ≥0,tsupport η⊆closedBall (0:P) ρ→
          let S (i : Fin 2) := nativeHoferCRLocalSmoothKernel p ε (Q i) η
          let B (i : Fin 2) (x : P) :=
            fderiv ℝ (S i) x ((0,1):P)-A x (fderiv ℝ (S i) x ((1,0):P))-
              nativeHoferCRLocalSmoothKernel p ε (F i) η x
          (∀ (i : Fin 2) (x : P),dist x p+ρ<ε→
            (∀ j,fderiv ℝ (S i) x (E j)=∫ y,η (x-y) • H i j y ∂μ) ∧
            B i x=∫ y,η (x-y) • (A y-A x) (H i 0 y) ∂μ) ∧
          ∀ i,IntegrableOn (B i) (ball p (ε-ρ)) ν ∧
            (∫ x in ball p (ε-ρ),‖B i x‖ ∂ν)≤
              ((M:ℝ)*ρ)*(∫ y,‖H i 0 y‖ ∂μ)*(∫ y,‖η y‖ ∂ν) := by
  obtain ⟨ε,hε,hUε,H,M,_hLip,_hQ,hH,_hFL,_hT,hSmooth⟩ :=
    actual_native_hofer_reflected_CR_same_ball_interior_kernel_system C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨ε,hε,hUε,H,M,hH,?_⟩
  intro η hη ρ hρ hηS
  have h := hSmooth η hη ρ hρ hηS
  refine ⟨?_,h.2.2⟩
  intro i x hx
  refine ⟨fun j=>((h.2.1 i x hx).1 j).trans
    (native_hofer_CR_kernel_eq_actual_restricted_integral p ε (H i j) η x),(h.2.1 i x hx).2.1⟩

#print axioms actual_both_weak_jets_smooth_interior_kernel_residual
end ActualHoferInteriorKernelAndCommutatorRaw
