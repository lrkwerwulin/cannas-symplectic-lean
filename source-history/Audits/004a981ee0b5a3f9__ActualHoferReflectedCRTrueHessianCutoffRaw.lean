import CannasHarness.Chapter11HoferNativeReflectedCRTrueHessianPlateauEstimate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16700000
set_option synthInstance.maxHeartbeats 920000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRTrueHessianCutoffRaw
local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def axis : Fin 2→P := ![(1,0),(0,1)]

theorem actual_true_reflected_Hessian_local_numeric_L2
    (M : NativeHoferCRMollifierSequence)
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z (0,1)=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z (1,0)))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
    let Q := fun (i : Fin 2) z=>fderiv ℝ f z (axis i)
    let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
      (axis i) z (fderiv ℝ f z (1,0))
    ∃ ε>0,ball p ε⊆U ∧
      (∀ z∈ball p ε,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)) ∧
      ∃ H : Fin 2→Fin 2→P→W, NativeHoferCRSameSmoothedMapStrongTwo M p ε (ε/2) f H ∧
        ∀ (a b c d : ℝ),Icc a b×ˢIcc c d⊆ball p (ε/2)→
          ∀ (χ : P→ℝ),ContDiff ℝ 1 χ→tsupport χ⊆Ioo a b×ˢIoo c d→
            ∀ S : Set P,IsOpen S→S⊆Ioc a b×ˢIoc c d→(∀ z∈S,χ z=1)→
              ∀ (Mχ Ms Mt MA : NNReal),
                (∀ z∈Icc a b×ˢIcc c d,
                  ‖χ z‖≤(Mχ:ℝ) ∧ ‖fderiv ℝ χ z (1,0)‖≤(Ms:ℝ) ∧
                  ‖fderiv ℝ χ z (0,1)‖≤(Mt:ℝ) ∧ ‖A z‖≤(MA:ℝ))→
                ∀ i,
                  (∫ z in S,‖H i 0 z‖^2 ∂μ)+(∫ z in S,‖H i 1 z‖^2 ∂μ)≤
                    32*((Mχ:ℝ)^2*(∫ z in Ioc a b×ˢIoc c d,‖F i z‖^2 ∂μ)+
                      ((Mt:ℝ)+(Ms:ℝ)*(MA:ℝ))^2*(∫ z in Ioc a b×ˢIoc c d,‖Q i z‖^2 ∂μ)) := by
  obtain ⟨ε,hε,hBU,hNear,H,hApprox,hCut⟩ :=
    actual_native_hofer_reflected_true_Hessian_cutoff_energy M C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨ε,hε,hBU,hNear,H,hApprox,fun a b c d hRect χ hχ hχS S hS hSR hOne Mχ Ms Mt MA hs i=>?_⟩
  exact native_hofer_CR_true_weak_Hessian_quantitative_plateau a b c d _ χ _ _ _ _
    (hCut a b c d hRect χ hχ hχS i) S hS hSR (fun _ hz=>hOne _ hz) Mχ Ms Mt MA hs

#print axioms actual_true_reflected_Hessian_local_numeric_L2
end ActualHoferReflectedCRTrueHessianCutoffRaw
