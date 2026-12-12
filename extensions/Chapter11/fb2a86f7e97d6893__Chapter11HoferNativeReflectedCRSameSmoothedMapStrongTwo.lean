import CannasHarness.Chapter11HoferNativeCRInteriorStrongTwoApproximation

/-! Apply the single-map local approximation to the actual reflected
curve and to the same native weak Hessian from the tested CR route. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15700000
set_option synthInstance.maxHeartbeats 835000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_reflected_CR_same_smoothed_map_strong_two
    (K : NativeHoferCRMollifierSequence)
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
    ∃ ε>0,ball p ε⊆U ∧
      let μ := Measure.restrict ν (ball p ε)
      ∃ H : Fin 2→Fin 2→P→W,
        MemLp f 2 μ ∧ (∀ i,MemLp (Q i) 2 μ) ∧ (∀ i j,MemLp (H i j) 2 μ) ∧
        (∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity μ f (Q i) φ (nativeHoferCRWeakAxis i)) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        NativeHoferCRSameSmoothedMapStrongTwo K p ε (ε/2) f H := by
  let f := nativeHoferEvenOddExtension v
  obtain ⟨ε,hε,hB,H,hQ,hH,_hFL,_hRL,_hR0,hFirst,hSecond,_hRes,_hSymm⟩ :=
    actual_native_hofer_reflected_CR_same_ball_weak_mixed_and_L2_forcing
      C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let μ := Measure.restrict ν (ball p ε)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hMeas : AEStronglyMeasurable f μ :=
    (hF.continuousOn.mono hB).aestronglyMeasurable measurableSet_ball
  have hBound : ∀ᵐ x ∂μ,‖f x‖≤r := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=ε))] with x hx
    have hh := hIm (hB hx)
    exact (show ‖f x‖<r by simpa only [mem_ball,dist_eq_norm,sub_zero] using hh).le
  have hfM : MemLp f 2 μ := MemLp.of_bound hMeas r hBound
  exact ⟨ε,hε,hB,H,hfM,hQ,hH,hFirst,hSecond,
    native_hofer_CR_same_smoothed_map_strong_two K p ε (ε/2)
      (by linarith) f H hfM hQ hH hFirst hSecond⟩

#print axioms actual_native_hofer_reflected_CR_same_smoothed_map_strong_two
end CannasHarness.Smooth.Ch11HoferNativeBoundary
