import CannasHarness.Chapter11HoferNativeReflectedCRActualMixedNormalThird

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19200000
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRMixedNormalThirdRaw

local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem one_actual_vector_rep_has_both_mixed_directions_for_C1_tests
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
    ∃ ε>0,ball p ε⊆U ∧ ∃ γ>0,γ<ε/8 ∧
      ∃ (H : Fin 2→Fin 2→P→W) (g : Fin 2→P→W) (B : Fin 2→ℝ),
        (∀ i,0≤B i) ∧
        (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          (∫ z in ball p ε,φ z • H i j z ∂ν)=
            -(∫ z in ball p ε,fderiv ℝ φ z (e j) • fderiv ℝ f z (e i) ∂ν)) ∧
        ∀ i,MemLp (g i) 2 (Measure.restrict ν (ball p γ)) ∧
          (∫ z in ball p γ,‖g i z‖^2 ∂ν)≤4*B i ∧
          ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
            let μ := Measure.restrict ν (ball p γ)
            Integrable (fun z=>φ z • g i z) μ ∧
            Integrable (fun z=>fderiv ℝ φ z (0,1) • H i 0 z) μ ∧
            Integrable (fun z=>fderiv ℝ φ z (1,0) • H i 1 z) μ ∧
            (∫ z,φ z • g i z ∂μ)= -(∫ z,fderiv ℝ φ z (0,1) • H i 0 z ∂μ) ∧
            (∫ z,φ z • g i z ∂μ)= -(∫ z,fderiv ℝ φ z (1,0) • H i 1 z ∂μ) := by
  dsimp only
  obtain ⟨ε,hε,hUε,γ,hγ,hγε,H,G,B,hB,hH,hT,_hD,hG,hNormal⟩ :=
    actual_native_hofer_reflected_has_mixed_normal_third_weak_derivatives C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨ε,hε,hUε,γ,hγ,hγε,H,(fun i=>G i 0),B,hB,hH,
    (fun i j φ hc hs=>(hT i j φ hc hs).2.2),?_⟩
  intro i
  obtain ⟨hm,hE,hTangent⟩ := hG i 0
  refine ⟨hm,hE,?_⟩
  intro φ hc hs
  have ht := hTangent φ hc hs
  have hn := hNormal i φ hc hs
  exact ⟨ht.1,ht.2.1,hn.2.1,ht.2.2,hn.2.2⟩

#print axioms one_actual_vector_rep_has_both_mixed_directions_for_C1_tests
end ActualHoferReflectedCRMixedNormalThirdRaw
