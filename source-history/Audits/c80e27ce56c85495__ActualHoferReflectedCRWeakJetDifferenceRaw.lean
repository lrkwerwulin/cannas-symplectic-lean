import CannasHarness.Chapter11HoferNativeReflectedCRTangentialWeakJetDifference
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17700000
set_option synthInstance.maxHeartbeats 1050000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRWeakJetDifferenceRaw
local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def axis : Fin 2→P := ![(1,0),(0,1)]

def quotient (q : P→W) (h : ℝ) (z : P) : W :=
  h⁻¹ • (q (z+h • ((0,1):P))-q z)

def signedSource (A : P→O) (F Hs : P→W) (h : ℝ) (z : P) : W :=
  h⁻¹ • (F (z+h • ((0,1):P))-F z)+
    (h⁻¹ • (A (z+h • ((0,1):P))-A z)) (Hs (z+h • ((0,1):P)))

theorem actual_reflected_tangent_shift_signed_weak_equation_and_source_bound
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
    ∃ ε>0,ball p ε⊆U ∧ ∃ (H : Fin 2→Fin 2→P→W) (K : NNReal),
      LipschitzOnWith K A (ball p ε) ∧
      ∀ h : ℝ,h≠0→|h|<ε/2→∀ i,
        let S := ball p (ε/2)
        let src := signedSource A (F i) (H i 0) h
        MemLp (quotient (Q i) h) 2 (Measure.restrict μ S) ∧
        MemLp (quotient (H i 0) h) 2 (Measure.restrict μ S) ∧
        MemLp (quotient (H i 1) h) 2 (Measure.restrict μ S) ∧
        MemLp src 2 (Measure.restrict μ S) ∧
        (∫ z in S,‖src z‖^2 ∂μ)≤
          2*(∫ z in S,‖quotient (F i) h z‖^2 ∂μ)+2*(K:ℝ)^2*(∫ y in ball p ε,‖H i 0 y‖^2 ∂μ) ∧
        (∫ z in S,‖src z‖^2 ∂μ)≤
          8*‖h⁻¹‖^2*(∫ y in ball p ε,‖F i y‖^2 ∂μ)+2*(K:ℝ)^2*(∫ y in ball p ε,‖H i 0 y‖^2 ∂μ) ∧
        (∀ᵐ z ∂(Measure.restrict μ S),quotient (H i 1) h z-A z (quotient (H i 0) h z)=src z) ∧
        ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→
          (∫ z in S,φ z • quotient (H i 0) h z ∂μ)=
            -(∫ z in S,fderiv ℝ φ z (1,0) • quotient (Q i) h z ∂μ) ∧
          (∫ z in S,φ z • quotient (H i 1) h z ∂μ)=
            -(∫ z in S,fderiv ℝ φ z (0,1) • quotient (Q i) h z ∂μ) := by
  obtain ⟨ε,hε,hB,H,K,hLip,_hH,_hTest,hs⟩ :=
    actual_native_hofer_reflected_weak_jet_tangential_difference_window C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨ε,hε,hB,H,K,hLip,fun h hh hb i=>?_⟩
  obtain ⟨hE,hData⟩ := hs h hh hb i
  have hk := hE.source_square
  rw [CannasHarness.Smooth.Ch11HoferNativeBoundary.native_hofer_CR_domain_basis_norm_one.2,mul_one] at hk
  exact ⟨hE.quotient_mem,hE.s_mem,hE.t_mem,hE.source_mem,hk,hData,hE.equation_ae,
    fun φ hc hs=>⟨(hE.tests φ hc hs).1.2.2,(hE.tests φ hc hs).2.2.2⟩⟩

#print axioms actual_reflected_tangent_shift_signed_weak_equation_and_source_bound
end ActualHoferReflectedCRWeakJetDifferenceRaw
