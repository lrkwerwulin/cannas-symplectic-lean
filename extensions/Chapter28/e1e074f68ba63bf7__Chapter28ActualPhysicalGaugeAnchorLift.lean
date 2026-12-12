import CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient

variable {N:Type} [Fintype N]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "A" => (N→ℝ)
local notation "G" => (N→Circle)

/-- A fixed actual phase, in the original marked coordinates and
period-one normalization. This is not a choice of a smooth log in C. -/
def actualPhysicalGaugeAnchorAngle (C:G) : A :=
  fun k↦Complex.arg (C k : ℂ)/(2*Real.pi)

omit [Fintype N] in
theorem actualPhysicalGaugeAnchorAngle_exp (C:G) :
    actualStockPeriodExp (actualPhysicalGaugeAnchorAngle C)=C := by
  funext k
  change Circle.exp (2*Real.pi*(Complex.arg (C k : ℂ)/(2*Real.pi)))=C k
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero),
    Circle.exp_arg]

/-- Add the actual physical covector of the period-one anchor
direction, centered at the same physical anchor q. -/
def actualPhysicalGaugeAbsorbedScalar (f:V→ℝ) (q:V) (C:G) : V→ℝ :=
  fun v↦f v+actualOriginalPhysicalAngleCovector (actualPhysicalGaugeAnchorAngle C) (v-q)

theorem actualPhysicalGaugeAbsorbedScalar_anchor (f:V→ℝ) (q:V) (C:G) :
    actualPhysicalGaugeAbsorbedScalar f q C q=f q := by
  simp [actualPhysicalGaugeAbsorbedScalar]

set_option backward.isDefEq.respectTransparency true in
theorem actualPhysicalGaugeAbsorbedScalar_contDiffOn
    (Q:Set V) (f:V→ℝ) (q:V) (C:G) (hf:ContDiffOn ℝ ∞ f Q) :
    ContDiffOn ℝ ∞ (actualPhysicalGaugeAbsorbedScalar f q C) Q := by
  let L := actualOriginalPhysicalAngleCovector (actualPhysicalGaugeAnchorAngle C)
  have hL : ContDiff ℝ ∞ (fun v:V↦L (v-q)) := L.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hf.add hL.contDiffOn

set_option backward.isDefEq.respectTransparency true in
theorem actualPhysicalGaugeAbsorbedScalar_angle
    (Q:Set V) (f:V→ℝ) (q:V) (C:G) (v:V) (hu:UniqueDiffWithinAt ℝ Q v)
    (hf:DifferentiableWithinAt ℝ f Q v) :
    actualPhysicalGaugeAngle Q (actualPhysicalGaugeAbsorbedScalar f q C) v =
      actualPhysicalGaugeAngle Q f v+actualPhysicalGaugeAnchorAngle C := by
  let c := actualPhysicalGaugeAnchorAngle C
  let L := actualOriginalPhysicalAngleCovector c
  have hL : HasFDerivAt (fun u:V↦L (u-q)) L v := by
    have hA := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=V) (F:=ℝ) (x:=v) L
    exact (hA.sub_const (L q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun u↦_root_.map_sub L u q))
  have hF := hf.hasFDerivWithinAt.add (hL.hasFDerivWithinAt (s:=Q))
  apply actualPhysicalGaugeAngle_of_hasFDerivWithinAt Q _ v _ hu
  rw [_root_.map_add]
  have he : actualOriginalPhysicalAngleCovector (actualPhysicalGaugeAngle Q f v)=
      fderivWithin ℝ f Q v := by
    ext w
    exact actualPhysicalGaugeAngle_covector Q f v w
  rw [he]
  exact hF

/-- Folding the actual anchor into a scalar retains the original
phase, including its physical marking and its factor 2π. -/
theorem actualPhysicalGaugeAbsorbedScalar_phase
    (Q:Set V) (f:V→ℝ) (q:V) (C:G) (v:V) (hu:UniqueDiffWithinAt ℝ Q v)
    (hf:DifferentiableWithinAt ℝ f Q v) :
    actualStockPeriodExp (actualPhysicalGaugeAngle Q (actualPhysicalGaugeAbsorbedScalar f q C) v)=
      C*actualStockPeriodExp (actualPhysicalGaugeAngle Q f v) := by
  rw [actualPhysicalGaugeAbsorbedScalar_angle Q f q C v hu hf,
    actualStockPeriodExp_add,actualPhysicalGaugeAnchorAngle_exp,mul_comm]

#print axioms actualPhysicalGaugeAnchorAngle_exp
#print axioms actualPhysicalGaugeAbsorbedScalar_anchor
#print axioms actualPhysicalGaugeAbsorbedScalar_contDiffOn
#print axioms actualPhysicalGaugeAbsorbedScalar_angle
#print axioms actualPhysicalGaugeAbsorbedScalar_phase
end CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
