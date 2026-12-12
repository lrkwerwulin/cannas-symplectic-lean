import CannasHarness.Chapter11HoferNativeReflectedCRUniformTangentialForcing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRUniformTangentSourceRaw

local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def tangentialIncrement (g : P→W) (h : ℝ) (z : P) : W :=
  h⁻¹ • (g (z+h • ((0,1):P))-g z)

def literalBranchSource (C : W→O) (f : P→W) (i : Fin 2) (z : P) : W :=
  let e : Fin 2→P := ![(1,0),(0,1)]
  let A' := if z.1≤0 then fderiv ℝ (fun w=>C (f w)) z
    else fderiv ℝ (fun w=>nativeHoferReflectedCoefficient (C (nativeHoferTargetConjugation (f w)))) z
  A' (e i) (fderiv ℝ f z (1,0))

theorem original_branch_source_tangent_increment_has_fixed_energy_budget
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
    let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
    let F := literalBranchSource C f
    ∃ ε>0,ball p ε⊆U ∧ ∃ (H : Fin 2→Fin 2→P→W) (K M N L : NNReal),
      ∀ h : ℝ,h≠0→|h|<ε/4→∀ i,
        let μ := Measure.restrict ν (ball p (ε/4))
        let G := fun z=>tangentialIncrement (F i) h z+
          (h⁻¹ • (A (z+h • ((0,1):P))-A z)) (H i 0 (z+h • ((0,1):P)))
        let B := 3*(((L:ℝ)*(N:ℝ)^2)^2*Measure.real ν (ball p (ε/4))+
          ((M:ℝ)*(N:ℝ))^2*((∫ z in ball p (ε/2),‖H i 1 z‖^2 ∂ν)+
            ∫ z in ball p (ε/2),‖H 0 1 z‖^2 ∂ν))
        MemLp G 2 μ ∧ (∀ᵐ z ∂μ,
          tangentialIncrement (H i 1) h z-A z (tangentialIncrement (H i 0) h z)=G z) ∧
        (∫ z,‖tangentialIncrement (F i) h z‖^2 ∂μ)≤B ∧
        (∫ z,‖G z‖^2 ∂μ)≤2*B+2*(K:ℝ)^2*(∫ z in ball p ε,‖H i 0 z‖^2 ∂ν) := by
  dsimp only
  obtain ⟨ε,hε,hsub,H,K,M,N,L,_hH,_hT,hBound⟩ :=
    actual_native_hofer_reflected_uniform_tangential_weak_jet_source C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨ε,hε,hsub,H,K,M,N,L,?_⟩
  intro h hh hs i
  obtain ⟨hx,_hQ,hB,hS⟩ := hBound h hh hs i
  have hF' : literalBranchSource C (nativeHoferEvenOddExtension v) i=
      fun z=>nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z
        (nativeHoferCRWeakFirst (nativeHoferEvenOddExtension v) 0 z) := by
    funext z
    unfold literalBranchSource nativeHoferReflectedCoefficientWeakPartial nativeHoferCRPiecewisePartial
    split <;> rfl
  simp only [hF']
  exact ⟨hx.source_mem,hx.equation_ae,hB,hS⟩

#print axioms original_branch_source_tangent_increment_has_fixed_energy_budget
end ActualHoferReflectedCRUniformTangentSourceRaw
