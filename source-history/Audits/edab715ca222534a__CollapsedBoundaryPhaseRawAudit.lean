import CannasHarness.Chapter28CollapsedBoundaryPhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology MeasureTheory
open scoped ContDiff Interval
namespace CollapsedBoundaryPhaseRawAudit
open CannasHarness.Chapter28SmoothAxisDivision
open CannasHarness.Chapter28CollapsedBoundaryPhase

section Division
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (f : X × ℝ → V) (U : Set X) (hU : IsOpen U) (r : ℝ)
  (hf : ContDiffOn ℝ ∞ f (U×ˢIoo (-r) r)) (h0 : ∀x∈U,f (x,0)=0)

example : ContDiffOn ℝ ∞ (axisDerivativeAverage f) (U×ˢIoo (-r) r) :=
  axisDerivativeAverage_contDiffOn f U hU r hf
example (z : X × ℝ) (hz : z∈U×ˢIoo (-r) r) : f z=z.2•axisDerivativeAverage f z :=
  axisDerivativeAverage_factor f U hU r hf h0 z hz
example (hOdd : ∀x∈U,∀s∈Ioo (-r) r,f (x,-s)= -f (x,s)) (x : X) (hx : x∈U) (s : ℝ)
    (hs : s∈Ioo (-r) r) : axisDerivativeAverage f (x,-s)=axisDerivativeAverage f (x,s) :=
  axisDerivativeAverage_even_of_odd f U hU r hf h0 hOdd x hx s hs
end Division

section Phase
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (F : X × ℂ → ℂ) (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
  (hF : ContDiffOn ℝ ∞ F (U×ˢ{z : ℂ | ‖z‖<r}))
  (hnorm : ∀x∈U,∀z : ℂ,‖z‖<r→‖F (x,z)‖=‖z‖)

example : Continuous (actualCollapsedBoundaryPhase F U hU r hr hF hnorm) :=
  actualCollapsedBoundaryPhase_continuous F U hU r hr hF hnorm
example (x : X) (hx : x∈U) :
    ‖axisDerivativeAverage (complexRealAxisSlice F) (x,0)‖=1 :=
  complexRealAxisQuotient_norm F U hU r hr hF hnorm x hx 0 ⟨neg_lt_zero.mpr hr,hr⟩
example (heq : ∀x∈U,∀z : ℂ,‖z‖<r→∀t : Circle,F (x,(t:ℂ)*z)=(t:ℂ)*F (x,z))
    (x : X) (hx : x∈U) (z : ℂ) (hz : ‖z‖<r) :
    F (x,z)=(actualCollapsedBoundaryPhase F U hU r hr hF hnorm
      ⟨(x,‖z‖^2),actualSquaredRadiusPoint_mem U r hr x hx z hz⟩ : ℂ)*z :=
  actualCollapsedBoundaryPhase_reconstruct F U hU r hr hF hnorm heq x hx z hz
end Phase

private def minusCoordinate (p : ℝ × ℂ) : ℂ := -p.2
private theorem minusCoordinate_smooth :
    ContDiffOn ℝ ∞ minusCoordinate ((univ : Set ℝ)×ˢ{z : ℂ | ‖z‖<(1:ℝ)}) :=
  contDiff_snd.neg.contDiffOn
private theorem minusCoordinate_norm :
    ∀x∈(univ : Set ℝ),∀z : ℂ,‖z‖<(1:ℝ)→‖minusCoordinate (x,z)‖=‖z‖ := by simp [minusCoordinate]

-- The boundary value is NOT assigned an arbitrary default (the test
-- rejects setting the phase to one at the collapsed coordinate).
theorem genuine_negative_phase_at_zero :
    actualCollapsedBoundaryPhase minusCoordinate univ isOpen_univ 1 zero_lt_one
      minusCoordinate_smooth minusCoordinate_norm
      ⟨((0:ℝ),(0:ℝ)),by simp [collapsedRadiusDomain]⟩=-(1:Circle) := by
  apply Circle.coe_injective
  change axisDerivativeAverage (complexRealAxisSlice minusCoordinate) (0,Real.sqrt 0)=((-(1:Circle)):ℂ)
  let L : (ℝ×ℝ)→L[ℝ]ℂ := -(Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hL : complexRealAxisSlice minusCoordinate=⇑L := rfl
  have hc (t : ℝ) : fderiv ℝ (complexRealAxisSlice minusCoordinate) ((0:ℝ),t*Real.sqrt 0) (0,1)=-(1:ℂ) := by
    rw [hL,ContinuousLinearMap.fderiv]
    simp [L]
  simp only [axisDerivativeAverage,hc,intervalIntegral.integral_const,sub_zero,one_smul,Circle.coe_one]
end CollapsedBoundaryPhaseRawAudit

#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.complexRealAxisSlice
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.complexRealAxisSlice_contDiffOn
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.complexRealAxisSlice_zero
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.complexRealAxisQuotient_norm_pos
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.complexRealAxisQuotient_norm
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.collapsedRadiusDomain
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.collapsedRadiusDomain_to_real_axis
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.actualCollapsedBoundaryPhase
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.actualCollapsedBoundaryPhase_continuous
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.actualSquaredRadiusPoint_mem
#print axioms CannasHarness.Chapter28CollapsedBoundaryPhase.actualCollapsedBoundaryPhase_reconstruct
#print axioms CannasHarness.Chapter28SmoothAxisDivision.axisDerivativeAverage
#print axioms CannasHarness.Chapter28SmoothAxisDivision.axisDerivativeAverage_contDiffOn
#print axioms CannasHarness.Chapter28SmoothAxisDivision.axisDerivativeAverage_factor
#print axioms CannasHarness.Chapter28SmoothAxisDivision.axisDerivativeAverage_even_of_odd
#print axioms CollapsedBoundaryPhaseRawAudit.genuine_negative_phase_at_zero
