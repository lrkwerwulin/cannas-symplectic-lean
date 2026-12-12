import CannasHarness.Chapter28CollapsedPhaseSquaredSmooth
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace SquareRadiusSmoothRawAudit
open CannasHarness.Chapter28SmoothAxisDivision
open CannasHarness.Chapter28CollapsedBoundaryPhase
open CannasHarness.Chapter28EvenAxisDerivativeData
open CannasHarness.Chapter28SquaredRadiusInteriorDerivative
open CannasHarness.Chapter28SquaredRadiusBoundaryDerivative
open CannasHarness.Chapter28SquareRadiusAllOrders
open CannasHarness.Chapter28CollapsedPhaseSquaredSmooth

section Even
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (f : X × ℝ → V) (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0 < r)
  (hf : ContDiffOn ℝ ∞ f (U ×ˢ Ioo (-r) r))
  (he : ∀ x ∈ U ×ˢ Ioo (-r) r, f (axisReflect X x) = f x)
example (p : X × ℝ) (hp : p ∈ U ×ˢ Ioo (0:ℝ) (r^2)) :
    HasFDerivAt (fun z ↦ f (z.1, Real.sqrt z.2))
      (squaredAxisDerivativeModel f (p.1,Real.sqrt p.2)) p :=
  evenAxisSquareDescend_hasFDerivAt_interior f U hU r hf he hr p hp

example (x : X) (hx : x ∈ U) :
    HasFDerivWithinAt (fun z ↦ f (z.1, Real.sqrt z.2))
      (squaredAxisDerivativeModel f (x,0)) (U ×ˢ Ico (0:ℝ) (r^2)) (x,0) := by
  have hh := evenAxisSquareDescend_hasFDerivWithinAt f U hU r hf he hr (x,0)
    ⟨hx,le_rfl,sq_pos_of_pos hr⟩
  change HasFDerivWithinAt (fun z : X × ℝ ↦ f (z.1,Real.sqrt z.2))
    (squaredAxisDerivativeModel f (x,Real.sqrt 0)) (U ×ˢ Ico (0:ℝ) (r^2)) (x,0) at hh
  simpa only [Real.sqrt_zero] using hh

example (k : ℕ) :
    ContDiffOn ℝ (k:ℕ∞ω) (fun z ↦ f (z.1,Real.sqrt z.2)) (U ×ˢ Ico (0:ℝ) (r^2)) :=
  evenAxisSquareDescend_contDiffOn_nat U hU r hr k f hf he

example : ContDiffOn ℝ ∞ (fun z ↦ f (z.1,Real.sqrt z.2)) (U ×ˢ Ico (0:ℝ) (r^2)) :=
  evenAxisSquareDescend_contDiffOn U hU r hr f hf he
end Even

section Phase
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (F : X × ℂ → ℂ) (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0 < r)
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ {z : ℂ | ‖z‖ < r}))
  (hn : ∀ x ∈ U, ∀ z : ℂ, ‖z‖ < r → ‖F (x,z)‖ = ‖z‖)
  (he : ∀ x ∈ U, ∀ z : ℂ, ‖z‖ < r → ∀ t : Circle, F (x,(t:ℂ)*z) = (t:ℂ)*F (x,z))
example : ∃ a : X × ℝ → ℂ, ContDiffOn ℝ ∞ a (U ×ˢ Ico (0:ℝ) (r^2)) ∧
      (∀ z ∈ U ×ˢ Ico (0:ℝ) (r^2), ‖a z‖ = 1) ∧
      ∀ x ∈ U, ∀ z : ℂ, ‖z‖ < r → F (x,z) = a (x,‖z‖^2)*z :=
  actualEquivariantBoundaryPhase_within_smooth F U hU r hr hF hn he

example (z : collapsedRadiusDomain U r) :
    axisDerivativeAverage (complexRealAxisSlice F) (z.val.1,Real.sqrt z.val.2) =
      (actualCollapsedBoundaryPhase F U hU r hr hF hn z : ℂ) :=
  actualCollapsedPhase_squared_eq F U hU r hr hF hn z
end Phase

private def twoSignedSquare (z : ℝ × ℝ) : ℝ := z.2^2
private def halfUnitStripe : Set (ℝ × ℝ) := univ ×ˢ Ico 0 1

/-- The actual boundary derivative is the vertical projection, not
a vanishing derivative assigned at the endpoint. -/
theorem nonzero_boundary_square_jet (x : ℝ) :
    HasFDerivWithinAt (evenAxisSquareDescend twoSignedSquare) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      halfUnitStripe (x,0) := by
  apply (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt.congr
  · intro z hz
    exact Real.sq_sqrt hz.2.1
  · simp [evenAxisSquareDescend,axisSquareRootCoordinate,twoSignedSquare]

/-- The same nonconstant even input has a genuine smooth output across
the whole closed-sided window. -/
theorem nonconstant_even_square_calibration :
    ContDiffOn ℝ ∞ (evenAxisSquareDescend twoSignedSquare) halfUnitStripe := by
  have hS : ContDiff ℝ ∞ twoSignedSquare := contDiff_snd.pow 2
  have he : ∀z∈(univ:Set ℝ) ×ˢ Ioo (-(1:ℝ)) 1,
      twoSignedSquare (axisReflect ℝ z)=twoSignedSquare z := by
    intro z _
    simp [axisReflect_apply,twoSignedSquare]
  simpa only [squaredAxisHalfWindow,one_pow,halfUnitStripe] using
    evenAxisSquareDescend_contDiffOn (univ:Set ℝ) isOpen_univ 1 zero_lt_one twoSignedSquare
      hS.contDiffOn he
end SquareRadiusSmoothRawAudit

#print axioms CannasHarness.Chapter28CollapsedPhaseSquaredSmooth.complexRealAxisSlice_odd_of_equivariant
#print axioms CannasHarness.Chapter28CollapsedPhaseSquaredSmooth.actualCollapsedPhase_squared_smooth
#print axioms CannasHarness.Chapter28CollapsedPhaseSquaredSmooth.actualCollapsedPhase_squared_eq
#print axioms CannasHarness.Chapter28CollapsedPhaseSquaredSmooth.actualEquivariantBoundaryPhase_within_smooth
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.axisReflect
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.axisHorizontalProjection
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.axisReflect_apply
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.axisHorizontalProjection_apply
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.axisReflect_mem
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.evenAxis_fderiv_reflect
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.axisTransverseDerivative
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.axisTransverseDerivative_contDiffOn
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.evenAxis_transverse_odd
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.evenAxis_transverse_zero
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.squaredAxisDerivativeModel
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.squaredAxisDerivativeModel_apply
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.squaredAxisDerivativeModel_contDiffOn
#print axioms CannasHarness.Chapter28EvenAxisDerivativeData.squaredAxisDerivativeModel_even
#print axioms CannasHarness.Chapter28SquareRadiusAllOrders.evenAxisSquareDescend_contDiffOn_nat
#print axioms CannasHarness.Chapter28SquareRadiusAllOrders.evenAxisSquareDescend_contDiffOn
#print axioms CannasHarness.Chapter28SquaredRadiusBoundaryDerivative.evenAxisSquareDescend_hasFDerivWithinAt
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.axisSquareRootCoordinate
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.evenAxisSquareDescend
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.evaluatedSquaredAxisDerivative
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.axisSquareRootCoordinate_continuous
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.squaredAxisHalfWindow
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.squaredAxisOpenWindow
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.squaredAxisOpenWindow_subset_half
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.squaredAxisHalfWindow_sqrt_mem
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.evenAxisSquareDescend_continuousOn
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.evaluatedSquaredAxisDerivative_continuousOn
#print axioms CannasHarness.Chapter28SquaredRadiusInteriorDerivative.evenAxisSquareDescend_hasFDerivAt_interior
#print axioms SquareRadiusSmoothRawAudit.nonzero_boundary_square_jet
#print axioms SquareRadiusSmoothRawAudit.nonconstant_even_square_calibration
