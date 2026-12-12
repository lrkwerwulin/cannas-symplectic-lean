import CannasHarness.Chapter11HoferNativeCRWeakDirectionalJensen

/-! The true first jets of the given reflected map are estimated using
their existing weak Hessian; the Hessian witness is never replaced by
an independently chosen function. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option synthInstance.maxHeartbeats 920000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_actual_first_jet_tangential_Jensen
    (f : P→W) (H : Fin 2→Fin 2→P→W) (p : P) (ε : ℝ) (hε : 0<ε)
    (hQ : ∀ i,MemLp (nativeHoferCRWeakFirst f i) 2 (Measure.restrict ν (ball p ε)))
    (hH : ∀ i,MemLp (H i 1) 2 (Measure.restrict ν (ball p ε)))
    (hTest : ∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε))
        (nativeHoferCRWeakFirst f i) (H i 1) φ domainT)
    (h : ℝ) (hh : h≠0) (hsmall : |h|<ε/4) (i : Fin 2) :
    MemLp (nativeHoferCRVectorDifference (nativeHoferCRWeakFirst f i) domainT h) 2
      (Measure.restrict ν (ball p (ε/4))) ∧
    (∫ z in ball p (ε/4),‖nativeHoferCRVectorDifference (nativeHoferCRWeakFirst f i) domainT h z‖^2 ∂ν)≤
      ∫ z in ball p (ε/2),‖H i 1 z‖^2 ∂ν := by
  have hN : ‖h • domainT‖=|h| := by
    rw [norm_smul,native_hofer_CR_domain_basis_norm_one.2,mul_one,Real.norm_eq_abs]
  exact native_hofer_CR_weak_directional_segment_Jensen p ε (ε/4) (ε/2) domainT h hh
    (by rw [hN]; linarith) (by linarith) _ _ (hQ i) (hH i) (hTest i)

theorem actual_native_hofer_reflected_true_tangential_first_jet_Jensen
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
    let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
    let Q := nativeHoferCRWeakFirst f
    let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
      (nativeHoferCRWeakAxis i) z (Q 0 z)
    ∃ ε>0,ball p ε⊆U ∧ ∃ (H : Fin 2→Fin 2→P→W),
      (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
      (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
        NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
      (∀ᵐ z ∂(Measure.restrict ν (ball p ε)),∀ i,H i 1 z-A z (H i 0 z)=F i z) ∧
      ∀ h : ℝ,h≠0→|h|<ε/4→∀ i,
        MemLp (nativeHoferCRVectorDifference (Q i) domainT h) 2 (Measure.restrict ν (ball p (ε/4))) ∧
        (∫ z in ball p (ε/4),‖nativeHoferCRVectorDifference (Q i) domainT h z‖^2 ∂ν)≤
          ∫ z in ball p (ε/2),‖H i 1 z‖^2 ∂ν := by
  dsimp only
  obtain ⟨ε,hε,hsub,H,hQ,hH,_hFM,hT,hAE⟩ :=
    actual_native_hofer_reflected_CR_same_ball_L2_residual_ae C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  exact ⟨ε,hε,hsub,H,hH,hT,hAE.mono (fun _ hz=>hz.2.2),
    fun h hh hs i=>native_hofer_CR_actual_first_jet_tangential_Jensen _ H p ε hε
      hQ (fun j=>hH j 1) (fun j=>hT j 1) h hh hs i⟩

#print axioms native_hofer_CR_actual_first_jet_tangential_Jensen
#print axioms actual_native_hofer_reflected_true_tangential_first_jet_Jensen
end CannasHarness.Smooth.Ch11HoferNativeBoundary
