import CannasHarness.Chapter28FiniteComplexBoundaryPhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Interval
namespace FiniteSquaredRadiusRawAudit
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Chapter28FiniteRadiusAxisDivision
open CannasHarness.Chapter28FiniteRadiusAxisParity
open CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel
open CannasHarness.Chapter28FiniteSquaredRadiusDerivative
open CannasHarness.Chapter28FiniteSquaredRadiusAllOrders
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteComplexBoundaryPhase

section Core
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (f : RadiusProduct ι X → V) (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
  (hf : ContDiffOn ℝ ∞ f (finiteSignedRadiusBox (ι:=ι) U r))
  (hEven : ∀(j : ι) (z : RadiusProduct ι X), z∈finiteSignedRadiusBox U r → f (radiusBoxFlip X j z)=f z)

example (i j : ι) (z : RadiusProduct ι X) (hz : z∈finiteSignedRadiusBox U r) :
    boxAxisDerivative f i (radiusBoxFlip X j z)=axisSign j i • boxAxisDerivative f i z :=
  boxAxisDerivative_parity_of_even f U hU r hf hEven i j z hz

example (j : ι) (z : RadiusProduct ι X) (hz : z∈finiteSignedRadiusBox U r) :
    finiteBoxDerivativeModel f (radiusBoxFlip X j z)=finiteBoxDerivativeModel f z :=
  finiteBoxDerivativeModel_even f U hU r hf hEven j z hz

example (p : RadiusProduct ι X) (hp : p∈finiteOpenSquaredRadiusBox U r) :
    HasFDerivAt (fun z ↦ f (z.1,fun i ↦ Real.sqrt (z.2 i))) (finiteBoxDescentDerivative f p) p :=
  finiteBoxSqrtDescend_hasFDerivAt_interior f U hU r hf hEven hr p hp

example (p : RadiusProduct ι X) (hp : p∈finiteHalfSquaredRadiusBox U r) :
    HasFDerivWithinAt (fun z ↦ f (z.1,fun i ↦ Real.sqrt (z.2 i)))
      (finiteBoxDescentDerivative f p) (U ×ˢ Set.pi univ (fun _ : ι ↦ Ico 0 (r^2))) p :=
  finiteBoxSqrtDescend_hasFDerivWithinAt f U hU r hf hEven hr p hp

example (k : ℕ) :
    ContDiffOn ℝ (k:ℕ∞ω) (fun z : RadiusProduct ι X ↦ f (z.1,fun i↦Real.sqrt (z.2 i)))
      (U ×ˢ Set.pi univ (fun _ : ι ↦ Ico 0 (r^2))) :=
  finiteBoxSqrtDescend_contDiffOn_nat U hU r hr k f hf hEven

example : ContDiffOn ℝ ∞ (fun z : RadiusProduct ι X ↦ f (z.1,fun i↦Real.sqrt (z.2 i)))
      (U ×ˢ Set.pi univ (fun _ : ι ↦ Ico 0 (r^2))) :=
  finiteBoxSqrtDescend_contDiffOn U hU r hr f hf hEven
end Core

section Phase
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (F : ComplexRadiusProduct ι X → (ι→ℂ)) (U : Set X) (r : ℝ)
  (hU : IsOpen U) (hr : 0<r)
  (hF : ContDiffOn ℝ ∞ F (finiteComplexDiskBox (ι:=ι) U r))
  (hN : ∀p∈finiteComplexDiskBox (ι:=ι) U r,∀i : ι,‖F p i‖=‖p.2 i‖)
  (hEq : ∀p∈finiteComplexDiskBox (ι:=ι) U r,∀t : ι→Circle,
    F (p.1,finiteCircleRotate t p.2)=finiteCircleRotate t (F p))

example : ContDiffOn ℝ ∞ (finiteComplexPhaseCoefficient F) (finiteHalfSquaredRadiusBox U r) :=
  finiteComplexPhaseCoefficient_smooth F U r hF hEq hU hr

example : Continuous (finiteActualCirclePhase F U r hU hr hF hN) :=
  finiteActualCirclePhase_continuous F U r hU hr hF hN hEq

example (p : ComplexRadiusProduct ι X) (hp : p∈finiteComplexDiskBox U r) (i : ι) :
    F p i=finiteComplexPhaseCoefficient F (p.1,fun j↦‖p.2 j‖^2) i*p.2 i :=
  finiteComplexPhaseCoefficient_reconstruct F U r hU hr hF hN hEq p hp i

example : ∃ a : RadiusProduct ι X→(ι→ℂ), ContDiffOn ℝ ∞ a (finiteHalfSquaredRadiusBox U r) ∧
      (∀z∈finiteHalfSquaredRadiusBox U r,∀i : ι,‖a z i‖=1) ∧
      ∀p∈finiteComplexDiskBox U r,∀i : ι,F p i=a (p.1,fun j↦‖p.2 j‖^2) i*p.2 i :=
  finiteActualEquivariantBoundaryPhase_within_smooth F U r hU hr hF hN hEq
end Phase

private def cornerPoly (z : RadiusProduct (Fin 2) ℝ) : ℝ := (z.2 0)^2+(z.2 1)^2
private def cornerWindow : Set (RadiusProduct (Fin 2) ℝ) :=
  finiteHalfSquaredRadiusBox univ 1

/-- Both genuine corners are exactly simultaneous: the differential
does not vanish on either true collapsed coordinate direction. -/
theorem genuine_two_wall_nonzero_corner_jet :
    HasFDerivWithinAt (finiteBoxSqrtDescend cornerPoly)
      (boxAxisEval ℝ (0:Fin 2)+boxAxisEval ℝ (1:Fin 2)) cornerWindow
      ((0:ℝ),(0:Fin 2→ℝ)) := by
  let L := boxAxisEval ℝ (0:Fin 2)+boxAxisEval ℝ (1:Fin 2)
  apply L.hasFDerivAt.hasFDerivWithinAt.congr'
  · intro z hz
    change (Real.sqrt (z.2 0))^2+(Real.sqrt (z.2 1))^2=z.2 0+z.2 1
    rw [Real.sq_sqrt (hz.2 0 (mem_univ 0)).1,Real.sq_sqrt (hz.2 1 (mem_univ 1)).1]
  · refine ⟨mem_univ _,?_⟩
    intro i _
    change (0:ℝ)∈Ico (0:ℝ) (1^2)
    norm_num

/-- A nonconstant true two-axis input obeys all-order smoothness on the
same closed-sided product, not only on each separated coordinate. -/
theorem genuine_two_wall_all_order_calibration :
    ContDiffOn ℝ ∞ (finiteBoxSqrtDescend cornerPoly) cornerWindow := by
  have hpoly : ContDiff ℝ ∞ cornerPoly :=
    ((boxAxisEval ℝ (0:Fin 2)).contDiff.pow 2).add ((boxAxisEval ℝ (1:Fin 2)).contDiff.pow 2)
  have hE (j : Fin 2) (z : RadiusProduct (Fin 2) ℝ)
      (_hz : z∈finiteSignedRadiusBox (univ:Set ℝ) 1) : cornerPoly (radiusBoxFlip ℝ j z)=cornerPoly z := by
    have h (i : Fin 2) : (axisSign j i)^2=(1:ℝ) := by by_cases h : i=j <;> simp [axisSign,h]
    simp only [cornerPoly,radiusBoxFlip_coord,mul_pow,h,one_mul]
  exact finiteBoxSqrtDescend_contDiffOn univ isOpen_univ 1 zero_lt_one cornerPoly hpoly.contDiffOn hE

private def negativeTwoRotation (p : ComplexRadiusProduct (Fin 2) ℝ) : Fin 2→ℂ := fun i↦ -p.2 i

/-- The actual coefficient at the joint collapse can be minus one;
there is no arbitrary assignment of identity phases at corners. -/
theorem real_negative_phase_at_joint_collapse (i : Fin 2) :
    finiteComplexPhaseCoefficient negativeTwoRotation ((0:ℝ),(0:Fin 2→ℝ)) i=-(1:ℂ) := by
  let L : RadiusProduct (Fin 2) ℝ→L[ℝ]ℂ := -(Complex.ofRealCLM.comp (boxAxisEval ℝ i))
  have hL : finiteComplexRealSlice negativeTwoRotation i=⇑L := rfl
  change finiteAxisAverage (finiteComplexRealSlice negativeTwoRotation i) i
    (finiteSignedSqrt ((0:ℝ),(0:Fin 2→ℝ)))=-(1:ℂ)
  unfold finiteAxisAverage
  have h (t : ℝ) : fderiv ℝ (finiteComplexRealSlice negativeTwoRotation i)
      (radiusBoxShrink ℝ i (finiteSignedSqrt ((0:ℝ),(0:Fin 2→ℝ)),t)) (boxAxisVector ℝ i)=-(1:ℂ) := by
    rw [hL,ContinuousLinearMap.fderiv]
    simp [L,boxAxisEval_apply,boxAxisVector]
  simp only [h,intervalIntegral.integral_const,sub_zero,one_smul]
end FiniteSquaredRadiusRawAudit

#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteComplexSquaredRadius
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteComplexSquaredRadius_mem
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteComplexRealSlice_zero_on_own_axis
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteComplexPhaseAxisAverage_unit_nonzero
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteComplexPhaseAxisAverage_unit
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteComplexPhaseCoefficient_unit
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteActualCirclePhase
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteActualCirclePhase_coe
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteActualCirclePhase_continuous
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteComplexPhaseCoefficient_reconstruct
#print axioms CannasHarness.Chapter28FiniteComplexBoundaryPhase.finiteActualEquivariantBoundaryPhase_within_smooth
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.ComplexRadiusProduct
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexDiskBox
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteCircleRotate
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexRealEmbed
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexRealSlice
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexRealEmbed_mem
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteCircleFlip
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteCircleFlip_coe
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexRealEmbed_flip
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexRealEmbed_contDiff
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexRealSlice_contDiffOn
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexRealSlice_character
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexPhaseCoefficient
#print axioms CannasHarness.Chapter28FiniteComplexRealSlice.finiteComplexPhaseCoefficient_smooth
#print axioms CannasHarness.Chapter28FiniteRadiusAxisDivision.finiteAxisAverage
#print axioms CannasHarness.Chapter28FiniteRadiusAxisDivision.finiteAxisAverage_contDiffOn
#print axioms CannasHarness.Chapter28FiniteRadiusAxisDivision.finiteAxisAverage_factor
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.boxAxisEval
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.boxAxisVector
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.boxAxisEval_apply
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.axisSign
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.axisSign_ne_zero
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.axisSign_abs
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxFlip
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxFlip_fst
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxFlip_coord
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxFlip_mem
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxFlip_vector
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxFlip_horizontal
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxShrink
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxShrink_coord
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxShrink_contDiff
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxShrink_mem
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxShrink_one
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxShrink_zero_axis
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxShrink_flip
#print axioms CannasHarness.Chapter28FiniteRadiusAxisGeometry.radiusBoxShrink_line_derivative
#print axioms CannasHarness.Chapter28FiniteRadiusAxisParity.radiusBoxFlip_fix_on_axis_zero
#print axioms CannasHarness.Chapter28FiniteRadiusAxisParity.boxAxisDerivative
#print axioms CannasHarness.Chapter28FiniteRadiusAxisParity.boxAxisDerivative_contDiffOn
#print axioms CannasHarness.Chapter28FiniteRadiusAxisParity.fderiv_radiusBoxFlip_mul
#print axioms CannasHarness.Chapter28FiniteRadiusAxisParity.boxAxisDerivative_parity_of_even
#print axioms CannasHarness.Chapter28FiniteRadiusAxisParity.parity_axis_eq_zero
#print axioms CannasHarness.Chapter28FiniteRadiusAxisParity.finiteAxisAverage_even_of_character
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusAllOrders.finiteBoxSqrtDescend_contDiffOn_nat
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusAllOrders.finiteBoxSqrtDescend_contDiffOn
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.RadiusProduct
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteSignedRadiusBox
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteOpenSquaredRadiusBox
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteHalfSquaredRadiusBox
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteSignedSqrt
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteSignedSqrt_mapsTo
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteOpenSquaredRadiusBox_subset_half
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteSignedSqrt_continuous
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteSignedRadiusBox_isOpen
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteOpenSquaredRadiusBox_isOpen
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteHalfSquaredRadiusBox_uniqueDiffOn
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusBox.finiteSquaredBox_hasFDerivWithinAt
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivative.boxSqrtPositiveDerivative
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivative.boxSqrtPositiveDerivative_apply
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivative.finiteSignedSqrt_hasFDerivAt_positive
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivative.finiteBoxSqrtDescend
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivative.finiteBoxDescentDerivative
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivative.finiteBoxSqrtDescend_continuousOn
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivative.finiteBoxDescentDerivative_continuousOn
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivative.finiteBoxSqrtDescend_hasFDerivAt_interior
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivative.finiteBoxSqrtDescend_hasFDerivWithinAt
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel.radiusBoxHorizontal
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel.radiusBoxHorizontal_apply
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel.radiusBox_decompose
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel.finiteBoxDerivativeModel
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel.finiteBoxDerivativeModel_apply
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel.finiteBoxDerivativeModel_contDiffOn
#print axioms CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel.finiteBoxDerivativeModel_even
#print axioms FiniteSquaredRadiusRawAudit.genuine_two_wall_nonzero_corner_jet
#print axioms FiniteSquaredRadiusRawAudit.genuine_two_wall_all_order_calibration
#print axioms FiniteSquaredRadiusRawAudit.real_negative_phase_at_joint_collapse
