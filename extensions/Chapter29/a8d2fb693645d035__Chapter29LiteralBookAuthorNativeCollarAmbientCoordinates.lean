import CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section

open Set Function Topology Complex ComplexConjugate
open scoped ContDiff
namespace CannasHarness.Chapter29LiteralBookAuthorNativeCollarAmbientCoordinates
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookSphereScalarInverse
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- The original author's physical w radii, with the literal π
coefficient and the two opposite signed height offsets. -/
def bookAuthorCollarAmbientRadius (b : Bool) (h : ℝ) : ℝ :=
  Real.sqrt ((if b then 1-h else 1+h) / Real.pi)

theorem bookAuthorCollarAmbientRadius_contDiffAt (b : Bool) (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (bookAuthorCollarAmbientRadius b) h := by
  cases b
  · have hp : 0 < (1+h) / Real.pi := div_pos (by linarith [hh.1]) Real.pi_pos
    exact (literal_positive_sqrt_contDiffAt ((1+h)/Real.pi) hp).comp h
      ((contDiff_const.add contDiff_id).div_const Real.pi).contDiffAt
  · have hp : 0 < (1-h) / Real.pi := div_pos (by linarith [hh.2]) Real.pi_pos
    exact (literal_positive_sqrt_contDiffAt ((1-h)/Real.pi) hp).comp h
      ((contDiff_const.sub contDiff_id).div_const Real.pi).contDiffAt

private theorem authorCollarOriginalHeight (w : BookAuthorIntervalLevel) :
    bookSphereHeight (bookAuthorNativeProjection w) = bookAuthorLevelHeight w :=
  (congrArg bookSphereHeight (bookAuthorDiagonalSphereHomeomorph_on_original w)).trans
    (bookAuthorLevelSphere_height w)

theorem bookAuthorCollarAmbientRadius_reads_actual_norm (b : Bool) (w : BookAuthorIntervalLevel) :
    ‖w.val (bookLevelBase b)‖ =
      bookAuthorCollarAmbientRadius b (bookSphereHeight (bookAuthorNativeProjection w)) := by
  rw [authorCollarOriginalHeight]
  cases b
  · change ‖w.val 0‖ = Real.sqrt ((1 + bookAuthorLevelHeight w)/Real.pi)
    have hn : (1 + bookAuthorLevelHeight w)/Real.pi = ‖w.val 0‖ ^ 2 := by
      apply (div_eq_iff Real.pi_ne_zero).mpr
      rw [bookAuthorHeight_north_denominator,Complex.normSq_eq_norm_sq,mul_comm]
    rw [hn,Real.sqrt_sq (norm_nonneg _)]
  · change ‖w.val 1‖ = Real.sqrt ((1 - bookAuthorLevelHeight w)/Real.pi)
    have hn : (1 - bookAuthorLevelHeight w)/Real.pi = ‖w.val 1‖ ^ 2 := by
      apply (div_eq_iff Real.pi_ne_zero).mpr
      rw [bookAuthorHeight_south_denominator,Complex.normSq_eq_norm_sq,mul_comm]
    rw [hn,Real.sqrt_sq (norm_nonneg _)]

theorem bookAuthorNativePhaseHeightCollar_ambientPivot (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    (bookAuthorNativePhaseHeightCollar b q).val.val (bookLevelBase b) =
      q.1.val * (bookAuthorCollarAmbientRadius b q.2.2.val : ℂ) := by
  let E := bookAuthorNativePhaseHeightCollar b
  let w := E q
  let z := w.val.val (bookLevelBase b)
  have hread := bookAuthorNativePhaseHeightCollar_pivot b w
  have hu : bookUnitize z = q.1 :=
    hread.symm.trans (congrArg (Prod.fst : BookAuthorPhaseHeightCollar → BookUnitPhase) (E.toEquiv.left_inv q))
  have hn : z ≠ 0 := (bookAuthorNativeOpenBandWindow b w).property
  have hR : ‖z‖ = bookAuthorCollarAmbientRadius b q.2.2.val :=
    (bookAuthorCollarAmbientRadius_reads_actual_norm b w.val).trans
      (congrArg (bookAuthorCollarAmbientRadius b) (bookAuthorNativePhaseHeightCollar_height b q))
  have h := congrArg Subtype.val hu
  change bookUnitizeValue z = q.1.val at h
  rw [bookUnitizeValue_of_ne hn] at h
  have h' := (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))).mp h
  rw [hR] at h'
  exact h'

theorem bookAuthorNativePhaseHeightCollar_ambientOpposite (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    (bookAuthorNativePhaseHeightCollar b q).val.val (bookLevelBase (!b)) =
      (bookGeometricPhaseProduct q.1 (bookAuthorCollarSignedPhase b q.2.1)).val *
        (bookAuthorCollarAmbientRadius (!b) q.2.2.val : ℂ) := by
  have he := bookAuthorNativePhaseHeightCollar_ambientPivot (!b) (bookAuthorNativeCollarChange b q)
  rw [bookAuthorNativeCollarChange_same_original] at he
  exact he

theorem bookAuthorNativePhaseHeightCollar_ambientNorth (q : BookAuthorPhaseHeightCollar) :
    (bookAuthorNativePhaseHeightCollar false q).val.val 0 =
      q.1.val * (Real.sqrt ((1+q.2.2.val)/Real.pi) : ℂ) ∧
    (bookAuthorNativePhaseHeightCollar false q).val.val 1 =
      q.1.val * q.2.1.val * (Real.sqrt ((1-q.2.2.val)/Real.pi) : ℂ) :=
  ⟨bookAuthorNativePhaseHeightCollar_ambientPivot false q,bookAuthorNativePhaseHeightCollar_ambientOpposite false q⟩

theorem bookAuthorNativePhaseHeightCollar_ambientSouth (q : BookAuthorPhaseHeightCollar) :
    (bookAuthorNativePhaseHeightCollar true q).val.val 0 =
      q.1.val * conj q.2.1.val * (Real.sqrt ((1+q.2.2.val)/Real.pi) : ℂ) ∧
    (bookAuthorNativePhaseHeightCollar true q).val.val 1 =
      q.1.val * (Real.sqrt ((1-q.2.2.val)/Real.pi) : ℂ) :=
  ⟨bookAuthorNativePhaseHeightCollar_ambientOpposite true q,bookAuthorNativePhaseHeightCollar_ambientPivot true q⟩

#print axioms bookAuthorCollarAmbientRadius_contDiffAt
#print axioms bookAuthorCollarAmbientRadius_reads_actual_norm
#print axioms bookAuthorNativePhaseHeightCollar_ambientPivot
#print axioms bookAuthorNativePhaseHeightCollar_ambientOpposite
#print axioms bookAuthorNativePhaseHeightCollar_ambientNorth
#print axioms bookAuthorNativePhaseHeightCollar_ambientSouth
end CannasHarness.Chapter29LiteralBookAuthorNativeCollarAmbientCoordinates
