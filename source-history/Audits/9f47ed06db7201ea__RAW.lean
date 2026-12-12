import CannasHarness.Chapter27ActualHW21PositiveRootSmooth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2100000
noncomputable section

open Set
open scoped ContDiff
open CannasHarness.Smooth.Ch27HW21PositivePolar
namespace CannasHW21PositiveRootRAW

abbrev V := ℝ × ℝ

/-- Genuine rank-two sheared operator and varying positive metric,
not just a scalar multiple or a fixed diagonal eigenbasis. -/
def rawShear (a b c : ℝ) : End V :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem rawShear_eval (a b c : ℝ) (x : V) :
    rawShear a b c x = (a * x.1 + c * x.2, b * x.2) := rfl

def rawMetric (t : ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun x y : V => (x.1-t*x.2)*(y.1-t*y.2)+x.2*y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem rawMetric_eval (t : ℝ) (x y : V) :
    rawMetric t x y = (x.1-t*x.2)*(y.1-t*y.2)+x.2*y.2 := rfl

private theorem raw_Pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) (x : V) (hx : x ≠ 0) :
    0 < a * (x.1-t*x.2)^2 + b * x.2^2 := by
  by_cases h0 : x.2 = 0
  · have h1 : x.1 ≠ 0 := by
      intro h
      exact hx (Prod.ext h h0)
    simp only [h0, mul_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact mul_pos ha (sq_pos_of_ne_zero h1)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
      (mul_pos hb (sq_pos_of_ne_zero h0))

theorem rawMovingMetricLocus (t : ℝ) : rawShear 4 9 (5*t) ∈ hw21PositiveMetricLocus V := by
  refine ⟨rawMetric t,?_,?_,?_,?_⟩
  · intro x y
    simp only [rawMetric_eval]
    ring
  · intro x hx
    have h := raw_Pos 1 1 (by norm_num) (by norm_num) t x hx
    rw [rawMetric_eval]
    nlinarith
  · intro x y
    simp only [rawMetric_eval, rawShear_eval]
    ring
  · intro x hx
    have h := raw_Pos 4 9 (by norm_num) (by norm_num) t x hx
    simp only [rawMetric_eval,rawShear_eval]
    convert h using 1; ring

/-- The actual canonical square root of the entire shear family,
including matrices that are nonsymmetric in the ambient coordinates. -/
theorem rawCanonicalShear (t : ℝ) :
    hw21PositiveRoot (rawShear 4 9 (5*t)) = rawShear 2 3 t := by
  refine hw21PositiveRoot_eq_of_fixedMetric (hw21PositiveMetricLocus_spectrum (rawMovingMetricLocus t))
    ?_ (rawMetric t) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro x
    change rawShear 2 3 t (rawShear 2 3 t x) = rawShear 4 9 (5*t) x
    simp only [rawShear_eval, Prod.mk.injEq]
    constructor <;> ring
  · intro x hx
    have h := raw_Pos 1 1 (by norm_num) (by norm_num) t x hx
    rw [rawMetric_eval]
    nlinarith
  · intro x hx
    have h := raw_Pos 2 3 (by norm_num) (by norm_num) t x hx
    simp only [rawMetric_eval,rawShear_eval]
    convert h using 1; ring

theorem rawActualShearSmooth :
    ContDiff ℝ ∞ (fun t : ℝ => hw21PositiveRoot (rawShear 4 9 (5*t))) := by
  rw [← contDiffOn_univ]
  apply hw21PositiveRoot_family_contDiffOn
  · suffices h : ContDiff ℝ ∞ (fun t : ℝ => rawShear 4 9 (5*t)) from h.contDiffOn
    have hForm : (fun t : ℝ => rawShear 4 9 (5*t)) =
        fun t : ℝ => rawShear 4 9 0 + (5*t) • rawShear 0 0 1 := by
      funext t
      apply ContinuousLinearMap.ext
      intro x
      change rawShear 4 9 (5*t) x = rawShear 4 9 0 x + (5*t) • rawShear 0 0 1 x
      simp [rawShear_eval]
    rw [hForm]
    exact contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
  · exact fun t _ => rawMovingMetricLocus t

#print axioms rawMovingMetricLocus
#print axioms rawCanonicalShear
#print axioms rawActualShearSmooth
end CannasHW21PositiveRootRAW
