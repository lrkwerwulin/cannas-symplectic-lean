import CannasHarness.Chapter11HoferNativeReflectedCRSameSmoothedMapStrongTwo
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 835000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedSameSmoothedMapStrongTwoRaw
local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def axis : Fin 2→P := ![(1,0),(0,1)]

def GenuineStrongSquaredError (B : Set P) (u : ℕ→P→W) (q : P→W) : Prop :=
  (∀ n,MemLp (fun x=>u n x-q x) 2 (Measure.restrict μ B)) ∧
  Tendsto (fun n=>∫ x in B,‖u n x-q x‖^2 ∂μ) atTop (𝓝 0)

theorem actual_one_reflected_smoothed_map_all_jets_strong_L2
    (K : NativeHoferCRMollifierSequence)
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
    let q (i : Fin 2) (x : P) := fderiv ℝ f x (axis i)
    ∃ ε>0,ball p ε⊆U ∧ ∃ (H : Fin 2→Fin 2→P→W) (u : ℕ→P→W),
      (∀ n x,u n x=∫ y in ball p ε,K.kernel n (x-y) • f y ∂μ) ∧
      (∀ n,ContDiff ℝ ∞ (u n)) ∧
      (∀ᶠ n in atTop,
        (∀ (i : Fin 2) (x : P),x∈ball p (ε/2)→
          fderiv ℝ (u n) x (axis i)=∫ y in ball p ε,K.kernel n (x-y) • q i y ∂μ) ∧
        (∀ (i j : Fin 2) (x : P),x∈ball p (ε/2)→
          fderiv ℝ (fun z=>fderiv ℝ (u n) z (axis i)) x (axis j)=
            ∫ y in ball p ε,K.kernel n (x-y) • H i j y ∂μ)) ∧
      GenuineStrongSquaredError (ball p (ε/2)) u f ∧
      (∀ i,GenuineStrongSquaredError (ball p (ε/2))
        (fun n x=>fderiv ℝ (u n) x (axis i)) (q i)) ∧
      (∀ i j,GenuineStrongSquaredError (ball p (ε/2))
        (fun n x=>fderiv ℝ (fun z=>fderiv ℝ (u n) z (axis i)) x (axis j)) (H i j)) := by
  let f := nativeHoferEvenOddExtension v
  obtain ⟨ε,hε,hB,H,_hf,_hQ,_hH,_hOne,_hTwo,h⟩ :=
    actual_native_hofer_reflected_CR_same_smoothed_map_strong_two K
      C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let u := fun n=>nativeHoferCRLocalSmoothKernel p ε f (K.kernel n)
  refine ⟨ε,hε,hB,H,u,fun n x=>native_hofer_CR_kernel_eq_actual_restricted_integral p ε f _ x,
    h.smooth,?_,h.value_strong,h.first_strong,h.second_strong⟩
  filter_upwards [h.matching] with n hn
  refine ⟨fun i x hx=>?_,fun i j x hx=>?_⟩
  · exact (hn.1 i hx).trans (native_hofer_CR_kernel_eq_actual_restricted_integral p ε
      (nativeHoferCRWeakFirst f i) _ x)
  · exact (hn.2 i j hx).trans (native_hofer_CR_kernel_eq_actual_restricted_integral p ε (H i j) _ x)

#print axioms actual_one_reflected_smoothed_map_all_jets_strong_L2
end ActualHoferReflectedSameSmoothedMapStrongTwoRaw
