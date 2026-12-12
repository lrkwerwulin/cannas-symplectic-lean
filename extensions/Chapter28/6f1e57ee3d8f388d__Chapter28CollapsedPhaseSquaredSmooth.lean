import CannasHarness.Chapter28SquareRadiusAllOrders
import CannasHarness.Chapter28CollapsedBoundaryPhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28CollapsedPhaseSquaredSmooth
open CannasHarness.Chapter28SmoothAxisDivision
open CannasHarness.Chapter28CollapsedBoundaryPhase
open CannasHarness.Chapter28EvenAxisDerivativeData
open CannasHarness.Chapter28SquaredRadiusInteriorDerivative
open CannasHarness.Chapter28SquareRadiusAllOrders

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (F : X × ℂ → ℂ) (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
  (hF : ContDiffOn ℝ ∞ F (U×ˢ{z : ℂ | ‖z‖ < r}))
  (hnorm : ∀x∈U,∀z : ℂ,‖z‖<r → ‖F (x,z)‖=‖z‖)
  (heq : ∀x∈U,∀z : ℂ,‖z‖<r → ∀t : Circle,F (x,(t:ℂ)*z)=(t:ℂ)*F (x,z))
local notation "W" => U×ˢIoo (-r) r
local notation "D" => collapsedRadiusDomain U r
local notation "f" => complexRealAxisSlice F
local notation "A" => axisDerivativeAverage f

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
include heq in
theorem complexRealAxisSlice_odd_of_equivariant (x : X) (hx : x∈U) (s : ℝ)
    (hs : s∈Ioo (-r) r) :
    f (x,-s)= -f (x,s) := by
  have hs' : ‖(s:ℂ)‖<r := by simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_lt.mpr hs
  simpa [complexRealAxisSlice] using heq x hx (s:ℂ) hs' (-(1:Circle))

include hU hr hF hnorm heq in
/-- Under actual circle equivariance the previously constructed,
boundary-filled phase has a smooth complex representative on the
whole closed-sided squared-radius window. -/
theorem actualCollapsedPhase_squared_smooth :
    ContDiffOn ℝ ∞ (evenAxisSquareDescend A) D := by
  have hf := complexRealAxisSlice_contDiffOn F U r hF
  apply evenAxisSquareDescend_contDiffOn U hU r hr A (axisDerivativeAverage_contDiffOn f U hU r hf)
  intro z hz
  exact axisDerivativeAverage_even_of_odd f U hU r hf
    (complexRealAxisSlice_zero F U r hr hnorm)
    (complexRealAxisSlice_odd_of_equivariant F U r heq) z.1 hz.1 z.2 hz.2

/-- This is pointwise the same earlier actual Circle phase, not merely
another representative away from the collapsed boundary. -/
theorem actualCollapsedPhase_squared_eq (z : D) :
    evenAxisSquareDescend A z.val=(actualCollapsedBoundaryPhase F U hU r hr hF hnorm z : ℂ) := rfl

include hU hr hF hnorm heq in
/-- Single raw application interface: actual jointly smooth phase
coefficient, unit modulus everywhere, and full original reconstruction
including all points on the collapsed axis. -/
theorem actualEquivariantBoundaryPhase_within_smooth :
    ∃ a : X × ℝ → ℂ, ContDiffOn ℝ ∞ a D ∧ (∀z∈D,‖a z‖=1) ∧
      ∀x∈U,∀z : ℂ,‖z‖<r → F (x,z)=a (x,‖z‖^2)*z := by
  refine ⟨evenAxisSquareDescend A,actualCollapsedPhase_squared_smooth F U hU r hr hF hnorm heq,?_,?_⟩
  · intro z hz
    rw [actualCollapsedPhase_squared_eq F U hU r hr hF hnorm ⟨z,hz⟩]
    exact Circle.norm_coe _
  · intro x hx z hz
    rw [actualCollapsedPhase_squared_eq F U hU r hr hF hnorm
      ⟨(x,‖z‖^2),actualSquaredRadiusPoint_mem U r hr x hx z hz⟩]
    exact actualCollapsedBoundaryPhase_reconstruct F U hU r hr hF hnorm heq x hx z hz
end CannasHarness.Chapter28CollapsedPhaseSquaredSmooth
