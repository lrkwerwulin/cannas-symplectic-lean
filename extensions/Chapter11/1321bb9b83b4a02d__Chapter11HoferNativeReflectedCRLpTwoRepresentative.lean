import CannasHarness.Chapter11HoferNativeRealRieszFromClosedKernel

/-! The first literal representative of the actual second
distribution pairing: a real Lp(2) class with the correct
restricted volume and all genuine local test identities.
The conclusion concerns the given reflected curve, not
regularity of a family or any existence theorem for curves. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 750000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal InnerProductSpace
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

/-- An actual L² class representing the second distribution pairing
on the genuine test functions in S. Integration is on the
original restricted product measure, not on an auxiliary model. -/
def NativeHoferCRActualTestLpTwoRepresentative
    (f : P→W) (ℓ : W→L[ℝ]ℝ) (e v : P) (S : Set P)
    (a b c d A : ℝ) : Prop :=
  let μ := nativeHoferCRRectMeasure a b c d
  ∃ g : NativeHoferCRRealLpTwo μ,‖g‖≤A ∧
    ∀ φ : nativeHoferCRLocalScalarTests S,
      Integrable (fun z=>g z*(φ : P→ℝ) z) μ ∧
        (∫ z,g z*(φ : P→ℝ) z ∂μ)=nativeHoferCRSecondDistributionPairing f ℓ e v φ a b c d

theorem actual_native_hofer_CR_Lp_two_representative_of_extension
    (f : P→W) (ℓ : W→L[ℝ]ℝ) (e v : P) {S : Set P}
    (a b c d : ℝ) (hS : S⊆Ioo a b×ˢIoo c d) (A : ℝ)
    (hE : NativeHoferCRActualTestLpTwoExtension f ℓ e v a b c d hS A) :
    NativeHoferCRActualTestLpTwoRepresentative f ℓ e v S a b c d A := by
  let μ := nativeHoferCRRectMeasure a b c d
  let T := nativeHoferCRLocalTestToRealLpTwo a b c d hS
  obtain ⟨_K,L,hK,hNorm,_hRestr,hVal⟩ := hE
  obtain ⟨g,hG,hRep⟩ := native_hofer_real_Lp_two_literal_Riesz μ L
  refine ⟨g,hG.trans_le (hNorm.trans_le hK),?_⟩
  intro φ
  have hm := native_hofer_CR_local_test_memLp_two a b c d hS φ
  have hae : (T φ : P→ℝ)=ᵐ[μ](φ : P→ℝ) := hm.coeFn_toLp
  refine ⟨(native_hofer_real_Lp_two_product_integrable μ g (T φ)).congr
    (hae.mono fun z hz=>congrArg (fun s=>g z*s) hz),?_⟩
  calc
    (∫ z,g z*(φ : P→ℝ) z ∂μ)=∫ z,(T φ) z*g z ∂μ := by
      refine integral_congr_ae (hae.mono fun z hz=>?_)
      change g z*(φ : P→ℝ) z=(T φ) z*g z
      rw [hz,mul_comm]
    _=L (T φ) := (hRep (T φ)).symm
    _=nativeHoferCRSecondDistributionPairing f ℓ e v φ a b c d := hVal φ

theorem actual_native_hofer_reflected_CR_local_second_pairing_Lp_two_representative
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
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
    ∃ a b c d ε : ℝ,0<ε∧ball p ε⊆Ioo a b×ˢIoo c d∧nativeHoferCRClosedRectangle a b c d⊆U∧
      ∀ e : P,∃ A≥0,∀ (ℓ : W→L[ℝ]ℝ),‖ℓ‖≤1→∀ w : P,(w=domainS∨w=domainT)→
        NativeHoferCRActualTestLpTwoRepresentative f ℓ e w (ball p ε) a b c d A := by
  let f := nativeHoferEvenOddExtension v
  obtain ⟨a,b,c,d,ε,hS,hε,hR,hE⟩ :=
    actual_native_hofer_reflected_CR_local_second_pairing_Lp_two_extension C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨a,b,c,d,ε,hε,hS,hR,?_⟩
  intro e
  obtain ⟨A,hA,hA'⟩ := hE e
  refine ⟨A,hA,?_⟩
  intro ℓ hℓ w hw
  exact actual_native_hofer_CR_Lp_two_representative_of_extension f ℓ e w a b c d hS A (hA' ℓ hℓ w hw)
#print axioms actual_native_hofer_CR_Lp_two_representative_of_extension
#print axioms actual_native_hofer_reflected_CR_local_second_pairing_Lp_two_representative
end CannasHarness.Smooth.Ch11HoferNativeBoundary
