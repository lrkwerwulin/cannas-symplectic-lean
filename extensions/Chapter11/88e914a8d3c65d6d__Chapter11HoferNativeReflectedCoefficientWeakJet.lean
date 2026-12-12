import CannasHarness.Chapter11HoferNativeCRMatchingBranchesWeakPartial

/-! True cross-axis weak partial of the actual chart's reflected
operator. The proven branch identifications include both closed
traces; their operator-norm bound is inherited locally. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 770000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

def nativeHoferReflectedCoefficientWeakPartial (C : W→O) (v : P→W) (e : P) : P→O :=
  nativeHoferCRPiecewisePartial (nativeHoferReflectionLeftBranch C (nativeHoferEvenOddExtension v))
    (nativeHoferReflectionRightBranch C (nativeHoferEvenOddExtension v)) e

def NativeHoferCRActualReflectedOperatorWeakTest
    (C : W→O) (v : P→W) (e : P) (φ : P→ℝ) (a b c d : ℝ) : Prop :=
  let μ := nativeHoferCRRectMeasure a b c d
  let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  let G := nativeHoferReflectedCoefficientWeakPartial C v e
  Integrable (fun z=>φ z • G z) μ ∧ Integrable (fun z=>fderiv ℝ φ z e • A z) μ ∧
    (∫ z,φ z • G z ∂μ)=-(∫ z,fderiv ℝ φ z e • A z ∂μ)

theorem actual_native_hofer_reflected_operator_weak_partial_on_rectangle
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (a b c d : ℝ) (ha : a≤0) (hb : 0≤b) (hcd : c≤d)
    (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆Ioo a b×ˢIoo c d)
    (e : P) (he : e=domainS∨e=domainT) :
    NativeHoferCRActualReflectedOperatorWeakTest C v e φ a b c d := by
  let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  let f := nativeHoferEvenOddExtension v
  let L := nativeHoferReflectionLeftBranch C f
  let R := nativeHoferReflectionRightBranch C f
  have h := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  exact native_hofer_CR_matching_branches_actual_weak_partial A L R hU h.leftC1 h.rightC1 a b c d
    ha hb hcd hRect (fun z hz h₀=>h.eqLeft ⟨hRect hz,h₀⟩)
    (fun z hz h₀=>h.eqRight ⟨hRect hz,h₀⟩) φ hφ hS e he

theorem actual_native_hofer_reflected_operator_locally_bounded_weak_partials
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (p : P) (hp : p∈U) :
    ∃ ρ>0,∃ K : NNReal,ball p ρ⊆U ∧
      (∀ z∈ball p ρ,∀ e : P,‖nativeHoferReflectedCoefficientWeakPartial C v e z‖≤(K:ℝ)*‖e‖) ∧
      ∀ (a b c d : ℝ),a≤0→0≤b→c≤d→nativeHoferCRClosedRectangle a b c d⊆ball p ρ→
        ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆Ioo a b×ˢIoo c d→
          ∀ e : P,(e=domainS∨e=domainT)→NativeHoferCRActualReflectedOperatorWeakTest C v e φ a b c d := by
  have h := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨ρ,hρ,K,hBall,_hLip,hBound⟩ := h.commonLocalBound p hp
  refine ⟨ρ,hρ,K,hBall,?_,?_⟩
  · intro z hz e
    have hzB := hBound z hz
    let f := nativeHoferEvenOddExtension v
    let L := nativeHoferReflectionLeftBranch C f
    let R := nativeHoferReflectionRightBranch C f
    change ‖(if z.1≤0 then fderiv ℝ L z e else fderiv ℝ R z e)‖≤(K:ℝ)*‖e‖
    by_cases h₀ : z.1≤0
    · rw [if_pos h₀]
      exact ((fderiv ℝ L z).le_opNorm e).trans (mul_le_mul_of_nonneg_right hzB.1 (norm_nonneg e))
    · rw [if_neg h₀]
      exact ((fderiv ℝ R z).le_opNorm e).trans (mul_le_mul_of_nonneg_right hzB.2.1 (norm_nonneg e))
  · intro a b c d ha hb hc hRect φ hφ hs e he
    exact actual_native_hofer_reflected_operator_weak_partial_on_rectangle C v hU hC hStd hTrace hF hIm
      a b c d ha hb hc (hRect.trans hBall) φ hφ hs e he
#print axioms actual_native_hofer_reflected_operator_weak_partial_on_rectangle
#print axioms actual_native_hofer_reflected_operator_locally_bounded_weak_partials
end CannasHarness.Smooth.Ch11HoferNativeBoundary
