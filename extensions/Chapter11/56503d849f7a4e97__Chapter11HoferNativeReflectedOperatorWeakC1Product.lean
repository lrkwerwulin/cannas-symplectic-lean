import CannasHarness.Chapter11HoferNativeReflectedCoefficientWeakJet

/-! Exact cross-axis weak product with a genuine C¹ vector input.
Applied to the actual CR equation the differentiated test identity
requires the additional C¹ first spatial partial stipulated below;
it is not inferred from the earlier L² weak Hessian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15600000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

theorem actual_native_hofer_reflected_operator_apply_C1_weak_product
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (q : P→W) (hq : ContDiffOn ℝ 1 q U)
    (a b c d : ℝ) (ha : a≤0) (hb : 0≤b) (hcd : c≤d)
    (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆Ioo a b×ˢIoo c d)
    (e : P) (he : e=domainS∨e=domainT) :
    let μ := nativeHoferCRRectMeasure a b c d
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let G := nativeHoferReflectedCoefficientWeakPartial C v e
    Integrable (fun z=>φ z • (A z (fderiv ℝ q z e)+G z (q z))) μ ∧
    Integrable (fun z=>fderiv ℝ φ z e • A z (q z)) μ ∧
      (∫ z,φ z • (A z (fderiv ℝ q z e)+G z (q z)) ∂μ)=
        -(∫ z,fderiv ℝ φ z e • A z (q z) ∂μ) := by
  let μ := nativeHoferCRRectMeasure a b c d
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  let G := nativeHoferReflectedCoefficientWeakPartial C v e
  let L := nativeHoferReflectionLeftBranch C f
  let R := nativeHoferReflectionRightBranch C f
  let l := fun z=>L z (q z)
  let w := fun z=>R z (q z)
  have h := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  have hL (z : P) (hz : z∈nativeHoferCRClosedRectangle a b c d) (h₀ : z.1≤0) : A z=L z :=
    h.eqLeft ⟨hRect hz,h₀⟩
  have hR (z : P) (hz : z∈nativeHoferCRClosedRectangle a b c d) (h₀ : 0≤z.1) : A z=R z :=
    h.eqRight ⟨hRect hz,h₀⟩
  have hW := native_hofer_CR_matching_branches_actual_weak_partial (fun z=>A z (q z)) l w hU
    (h.leftC1.clm_apply hq) (h.rightC1.clm_apply hq) a b c d ha hb hcd hRect
    (fun z hz h₀=>congrArg (fun T : O=>T (q z)) (hL z hz h₀))
    (fun z hz h₀=>congrArg (fun T : O=>T (q z)) (hR z hz h₀)) φ hφ hS e he
  have hEq : (fun z=>φ z • nativeHoferCRPiecewisePartial l w e z) =ᵐ[μ]
      fun z=>φ z • (A z (fderiv ℝ q z e)+G z (q z)) := by
    filter_upwards [ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)] with z hz
    have hzR := native_hofer_CR_rectangle_subset_closed a b c d hz
    have hzU := hRect hzR
    have hqa : DifferentiableAt ℝ q z := ((hq z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    have hLa : DifferentiableAt ℝ L z :=
      ((h.leftC1 z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    have hRa : DifferentiableAt ℝ R z :=
      ((h.rightC1 z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    change φ z • (if z.1≤0 then fderiv ℝ l z e else fderiv ℝ w z e)=
      φ z • (A z (fderiv ℝ q z e)+(if z.1≤0 then fderiv ℝ L z e else fderiv ℝ R z e) (q z))
    by_cases h₀ : z.1≤0
    · rw [if_pos h₀,if_pos h₀,hL z hzR h₀]
      have hD : fderiv ℝ l z=(L z).comp (fderiv ℝ q z)+(fderiv ℝ L z).flip (q z) :=
        fderiv_clm_apply hLa hqa
      rw [hD]
      rfl
    · rw [if_neg h₀,if_neg h₀,hR z hzR (le_of_lt (not_le.mp h₀))]
      have hD : fderiv ℝ w z=(R z).comp (fderiv ℝ q z)+(fderiv ℝ R z).flip (q z) :=
        fderiv_clm_apply hRa hqa
      rw [hD]
      rfl
  exact ⟨hW.1.congr hEq,hW.2.1,(integral_congr_ae hEq).symm.trans hW.2.2⟩

/-- Genuine differentiated CR test formula with the explicit extra
hypothesis that the actual spatial partial is C¹. In particular
the result does not assert this extra hypothesis for a C¹ curve. -/
theorem actual_native_hofer_reflected_CR_weak_differentiated_if_spatial_partial_C1
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (hQs : ContDiffOn ℝ 1 (fun z=>fderiv ℝ (nativeHoferEvenOddExtension v) z domainS) U)
    (a b c d : ℝ) (ha : a≤0) (hb : 0≤b) (hcd : c≤d)
    (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆Ioo a b×ˢIoo c d)
    (e : P) (he : e=domainS∨e=domainT) :
    let μ := nativeHoferCRRectMeasure a b c d
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let G := nativeHoferReflectedCoefficientWeakPartial C v e
    let Qs := fun z=>fderiv ℝ f z domainS
    let Qt := fun z=>fderiv ℝ f z domainT
    Integrable (fun z=>φ z • (A z (fderiv ℝ Qs z e)+G z (Qs z))) μ ∧
    Integrable (fun z=>fderiv ℝ φ z e • Qt z) μ ∧
      (∫ z,φ z • (A z (fderiv ℝ Qs z e)+G z (Qs z)) ∂μ)=
        -(∫ z,fderiv ℝ φ z e • Qt z ∂μ) := by
  let μ := nativeHoferCRRectMeasure a b c d
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  let Qs := fun z=>fderiv ℝ f z domainS
  let Qt := fun z=>fderiv ℝ f z domainT
  have h := actual_native_hofer_reflected_operator_apply_C1_weak_product C v hU hC hStd hTrace hF hIm
    Qs hQs a b c d ha hb hcd hRect φ hφ hS e he
  have hh : (fun z=>fderiv ℝ φ z e • A z (Qs z))=ᵐ[μ]fun z=>fderiv ℝ φ z e • Qt z := by
    filter_upwards [ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)] with z hz
    have hzU := hRect (native_hofer_CR_rectangle_subset_closed a b c d hz)
    exact congrArg (fun w=>fderiv ℝ φ z e • w) (hCR z hzU).symm
  exact ⟨h.1,h.2.1.congr hh,h.2.2.trans (congrArg Neg.neg (integral_congr_ae hh))⟩
#print axioms actual_native_hofer_reflected_operator_apply_C1_weak_product
#print axioms actual_native_hofer_reflected_CR_weak_differentiated_if_spatial_partial_C1
end CannasHarness.Smooth.Ch11HoferNativeBoundary
