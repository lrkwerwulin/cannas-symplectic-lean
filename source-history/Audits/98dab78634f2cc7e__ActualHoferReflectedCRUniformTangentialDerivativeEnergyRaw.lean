import CannasHarness.Chapter11HoferNativeReflectedCRWeakTangentialCutoffEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRUniformTangentialDerivativeEnergyRaw

local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def physicalTangentIncrement (g : P→W) (h : ℝ) (z : P) : W :=
  h⁻¹ • (g (z+h • ((0,1):P))-g z)

theorem uniform_energy_of_both_actual_weak_derivative_increments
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
    ∃ ε>0,ball p ε⊆U ∧ ∃ γ>0,γ<ε/8 ∧ ∃ (H : Fin 2→Fin 2→P→W) (B : Fin 2→ℝ),
      (∀ i,0≤B i) ∧
      (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
      (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
        (∫ z in ball p ε,φ z • H i j z ∂ν)=
          -(∫ z in ball p ε,fderiv ℝ φ z (e j) • fderiv ℝ f z (e i) ∂ν)) ∧
      ∀ h : ℝ,h≠0→|h|<ε/4→∀ i,
        (∀ j,MemLp (physicalTangentIncrement (H i j) h) 2 (Measure.restrict ν (ball p γ))) ∧
        (∫ z in ball p γ,‖physicalTangentIncrement (H i 0) h z‖^2 ∂ν)+
          (∫ z in ball p γ,‖physicalTangentIncrement (H i 1) h z‖^2 ∂ν)≤B i := by
  dsimp only
  obtain ⟨ε,hε,hBU,γ,hγ,hγ',H,B,hB,hH,hT,hD⟩ :=
    actual_native_hofer_reflected_weak_tangential_derivative_energy C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  exact ⟨ε,hε,hBU,γ,hγ,hγ',H,B,hB,hH,fun i j φ hφ hφS=>(hT i j φ hφ hφS).2.2,hD⟩

#print axioms uniform_energy_of_both_actual_weak_derivative_increments
end ActualHoferReflectedCRUniformTangentialDerivativeEnergyRaw
