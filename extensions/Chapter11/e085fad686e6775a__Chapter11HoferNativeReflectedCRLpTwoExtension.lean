import CannasHarness.Chapter11HoferNativeCRSecondPairingLinearity
import CannasHarness.Chapter11HoferNativeHahnBanachOnTestImage

/-! The bounded linear functional on the actual Lp(2) image of
same-curve tests and its norm-preserving real Hahn–Banach extension.
An extension is not yet a representing weak-derivative function. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 730000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

def NativeHoferCRActualTestLpTwoExtension
    (f : P→W) (ℓ : W→L[ℝ]ℝ) (e v : P) {S : Set P}
    (a b c d : ℝ) (hS : S⊆Ioo a b×ˢIoo c d) (A : ℝ) : Prop :=
  let T := nativeHoferCRLocalTestToRealLpTwo a b c d hS
  ∃ (K : LinearMap.range T→L[ℝ]ℝ)
    (L : NativeHoferCRRealLpTwo (nativeHoferCRRectMeasure a b c d)→L[ℝ]ℝ),
    ‖K‖≤A ∧ ‖L‖=‖K‖ ∧ (∀ y : LinearMap.range T,L y=K y) ∧
      ∀ φ : nativeHoferCRLocalScalarTests S,
        L (T φ)=nativeHoferCRSecondDistributionPairing f ℓ e v φ a b c d

theorem actual_native_hofer_CR_second_pairing_extends_on_real_Lp_two
    (f : P→W) {U : Set P} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (a b c d : ℝ) (hR : nativeHoferCRClosedRectangle a b c d⊆U)
    {S : Set P} (hS : S⊆Ioo a b×ˢIoo c d)
    (ℓ : W→L[ℝ]ℝ) (e v : P) {A : ℝ} (hA : 0≤A)
    (hBound : ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆S→
      ‖nativeHoferCRSecondDistributionPairing f ℓ e v φ a b c d‖≤
        A*Real.sqrt (∫ z,φ z^2 ∂nativeHoferCRRectMeasure a b c d)) :
    NativeHoferCRActualTestLpTwoExtension f ℓ e v a b c d hS A := by
  let T := nativeHoferCRLocalTestToRealLpTwo a b c d hS
  let J := nativeHoferCRLocalSecondPairingLinear f hU hf a b c d hR S ℓ e v
  have hB (φ : nativeHoferCRLocalScalarTests S) : ‖J φ‖≤A*‖T φ‖ := by
    have hφ : ContDiff ℝ 1 (φ : P→ℝ) ∧ tsupport (φ : P→ℝ)⊆S := φ.property
    change ‖nativeHoferCRSecondDistributionPairing f ℓ e v φ a b c d‖≤A*‖T φ‖
    rw [show ‖T φ‖=Real.sqrt (∫ z,(φ : P→ℝ) z^2 ∂nativeHoferCRRectMeasure a b c d)
      from native_hofer_CR_local_test_to_Lp_two_norm a b c d hS φ]
    exact hBound φ hφ.1 hφ.2
  exact native_hofer_CR_pairing_hahn_banach_from_test_image T J hA hB

theorem native_hofer_CR_same_real_Lp_two_test_same_actual_pairing
    (f : P→W) (ℓ : W→L[ℝ]ℝ) (e v : P) {S : Set P}
    (a b c d : ℝ) (hS : S⊆Ioo a b×ˢIoo c d) (A : ℝ)
    (h : NativeHoferCRActualTestLpTwoExtension f ℓ e v a b c d hS A)
    (φ ψ : nativeHoferCRLocalScalarTests S)
    (hEq : (φ : P→ℝ)=ᵐ[nativeHoferCRRectMeasure a b c d](ψ : P→ℝ)) :
    nativeHoferCRSecondDistributionPairing f ℓ e v φ a b c d=
      nativeHoferCRSecondDistributionPairing f ℓ e v ψ a b c d := by
  obtain ⟨_K,L,_hK,_hNorm,_hExt,hVal⟩ := h
  have hi : nativeHoferCRLocalTestToRealLpTwo a b c d hS φ=
      nativeHoferCRLocalTestToRealLpTwo a b c d hS ψ :=
    MemLp.toLp_congr (native_hofer_CR_local_test_memLp_two a b c d hS φ)
      (native_hofer_CR_local_test_memLp_two a b c d hS ψ) hEq
  exact (hVal φ).symm.trans ((congrArg L hi).trans (hVal ψ))

theorem actual_native_hofer_reflected_CR_local_second_pairing_Lp_two_extension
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
    ∃ a b c d ε : ℝ, ∃ hS : ball p ε⊆Ioo a b×ˢIoo c d,
      0<ε ∧ nativeHoferCRClosedRectangle a b c d⊆U ∧
        ∀ e : P,∃ A≥0,∀ (ℓ : W→L[ℝ]ℝ),‖ℓ‖≤1→∀ w : P,(w=domainS∨w=domainT)→
          NativeHoferCRActualTestLpTwoExtension f ℓ e w a b c d hS A := by
  let f := nativeHoferEvenOddExtension v
  obtain ⟨a,b,c,d,ε,hε,hS,hR,hB⟩ :=
    actual_native_hofer_reflected_CR_local_distribution_L2_test_bound C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨a,b,c,d,ε,hS,hε,hR,?_⟩
  intro e
  obtain ⟨A,hA,hA'⟩ := hB e
  refine ⟨A,hA,?_⟩
  intro ℓ hℓ w hw
  exact actual_native_hofer_CR_second_pairing_extends_on_real_Lp_two f hU hF a b c d hR hS ℓ e w hA
    (hA' ℓ hℓ w hw)
#print axioms actual_native_hofer_CR_second_pairing_extends_on_real_Lp_two
#print axioms native_hofer_CR_same_real_Lp_two_test_same_actual_pairing
#print axioms actual_native_hofer_reflected_CR_local_second_pairing_Lp_two_extension
end CannasHarness.Smooth.Ch11HoferNativeBoundary
