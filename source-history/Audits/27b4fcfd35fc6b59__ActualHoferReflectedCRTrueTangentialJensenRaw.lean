import CannasHarness.Chapter11HoferNativeReflectedCRTrueTangentialJensen

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRTrueTangentialJensenRaw

local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_tangent_difference_of_both_real_first_partials
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) (r : ℝ)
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
    let e : Fin 2→P := ![(1,0),(0,1)]
    ∃ ε>0,ball p ε⊆U ∧ ∃ (H : Fin 2→Fin 2→P→W),
      (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
      (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
        (∫ z in ball p ε,φ z • H i j z ∂ν)=
          -(∫ z in ball p ε,fderiv ℝ φ z (e j) • fderiv ℝ f z (e i) ∂ν)) ∧
      (∀ᵐ z ∂(Measure.restrict ν (ball p ε)),∀ i,
        H i 1 z-nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z (H i 0 z)=
          nativeHoferReflectedCoefficientWeakPartial C v (e i) z (fderiv ℝ f z (1,0))) ∧
      ∀ h : ℝ,h≠0→|h|<ε/4→∀ i,
        (∫ z in ball p (ε/4),
          ‖h⁻¹ • (fderiv ℝ f (z+h • (0,1)) (e i)-fderiv ℝ f z (e i))‖^2 ∂ν)≤
        ∫ z in ball p (ε/2),‖H i 1 z‖^2 ∂ν := by
  dsimp only
  obtain ⟨ε,hε,hsub,H,hM,hT,hAE,hJ⟩ :=
    actual_native_hofer_reflected_true_tangential_first_jet_Jensen C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  exact ⟨ε,hε,hsub,H,hM,fun i j φ hc hs=>(hT i j φ hc hs).2.2,hAE,
    fun h hh hs i=>(hJ h hh hs i).2⟩

#print axioms actual_tangent_difference_of_both_real_first_partials
end ActualHoferReflectedCRTrueTangentialJensenRaw
