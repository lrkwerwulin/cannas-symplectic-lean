import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A positive local tube budget has a concrete positive Lipschitz
minorant, even on a noncompact metric base. Quartering this minorant
guarantees that a nearest-point candidate at distance at most twice
the new radius is still inside the original local tube budget. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch06PositiveLipschitzTubeRadius
open Set Function Topology

variable {X : Type*} [MetricSpace X]

def coneBudget (a : X → ℝ) (x : X) : Set ℝ :=
  range (fun y : X => a y + dist x y)

def lipschitzMinorant (a : X → ℝ) (x : X) : ℝ := sInf (coneBudget a x)

theorem coneBudget_nonempty (a : X → ℝ) (x : X) : (coneBudget a x).Nonempty :=
  ⟨_,mem_range_self x⟩

theorem coneBudget_bddBelow (a : X → ℝ) (ha : ∀ x,0 ≤ a x) (x : X) :
    BddBelow (coneBudget a x) := by
  refine ⟨0,?_⟩
  rintro v ⟨y,rfl⟩
  exact add_nonneg (ha y) dist_nonneg

theorem minorant_le_budget (a : X → ℝ) (ha : ∀ x,0 ≤ a x) (x : X) :
    lipschitzMinorant a x ≤ a x := by
  have e : a x ∈ coneBudget a x := by
    exact ⟨x,by change a x+dist x x=a x;rw [dist_self,add_zero]⟩
  exact csInf_le (coneBudget_bddBelow a ha x) e

theorem minorant_is_positive (a : X → ℝ) (ha0 : ∀ x,0 < a x)
    (ha : Continuous a) (x : X) : 0 < lipschitzMinorant a x := by
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (ha.continuousAt (x:=x))
    (a x/2) (half_pos (ha0 x))
  have hmin : 0 < min (a x/2) δ := lt_min (half_pos (ha0 x)) hδ
  refine hmin.trans_le (le_csInf (coneBudget_nonempty a x) ?_)
  rintro _ ⟨y,rfl⟩
  by_cases hxy : dist y x < δ
  · have h := hnear hxy
    rw [Real.dist_eq,abs_lt] at h
    have h' : a x/2 ≤ a y + dist x y := by linarith [h.1,dist_nonneg (x:=x) (y:=y)]
    exact (min_le_left _ _).trans h'
  · have h : δ ≤ dist x y := by rw [dist_comm];exact le_of_not_gt hxy
    exact (min_le_right _ _).trans (h.trans (le_add_of_nonneg_left (ha0 y).le))

theorem minorant_le_add_dist (a : X → ℝ) (ha : ∀ x,0 ≤ a x) (x y : X) :
    lipschitzMinorant a x ≤ lipschitzMinorant a y + dist x y := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (coneBudget_nonempty a y)
  rintro _ ⟨z,rfl⟩
  have h := csInf_le (coneBudget_bddBelow a ha x) (show a z+dist x z ∈ coneBudget a x from
    mem_range_self z)
  have hd := dist_triangle x y z
  change lipschitzMinorant a x ≤ a z + dist x z at h
  change lipschitzMinorant a x - dist x y ≤ a z + dist y z
  linarith

theorem minorant_lipschitz (a : X → ℝ) (ha : ∀ x,0 ≤ a x) :
    LipschitzWith 1 (lipschitzMinorant a) :=
  LipschitzWith.of_le_add (minorant_le_add_dist a ha)

def nearestSafeRadius (a : X → ℝ) (x : X) : ℝ := lipschitzMinorant a x / 4

theorem nearestSafeRadius_continuous (a : X → ℝ) (ha : ∀ x,0 ≤ a x) :
    Continuous (nearestSafeRadius a) :=
  (minorant_lipschitz a ha).continuous.div_const _

theorem nearestSafeRadius_pos (a : X → ℝ) (ha0 : ∀ x,0 < a x) (ha : Continuous a) (x : X) :
    0 < nearestSafeRadius a x :=
  div_pos (minorant_is_positive a ha0 ha x) (by norm_num)

theorem nearestSafeRadius_le (a : X → ℝ) (ha : ∀ x,0 ≤ a x) (x : X) :
    nearestSafeRadius a x ≤ a x / 4 :=
  div_le_div_of_nonneg_right (minorant_le_budget a ha x) (by norm_num)

theorem nearby_budget_keeps_nearest_candidate
    (a : X → ℝ) (ha : ∀ x,0 ≤ a x) {x y : X}
    (hxy : dist x y ≤ 2 * nearestSafeRadius a x) :
    2 * nearestSafeRadius a x ≤ a y := by
  have h := minorant_le_add_dist a ha x y
  have hl := minorant_le_budget a ha y
  change dist x y ≤ 2*(lipschitzMinorant a x/4) at hxy
  change 2*(lipschitzMinorant a x/4) ≤ a y
  linarith

def decayingBudget {E : Type*} [NormedAddCommGroup E] (s : Set E) (a : s → ℝ) (x : s) : ℝ :=
  min (a x) ((1+‖(x:E)‖)⁻¹)

theorem decayingBudget_continuous {E : Type*} [NormedAddCommGroup E] (s : Set E)
    (a : s → ℝ) (ha : Continuous a) : Continuous (decayingBudget s a) :=
  ha.min ((continuous_const.add (continuous_subtype_val.norm)).inv₀
    (fun x => (by linarith [norm_nonneg (x:E)] : 0 < 1+‖(x:E)‖).ne'))

theorem decayingBudget_positive {E : Type*} [NormedAddCommGroup E] (s : Set E)
    (a : s → ℝ) (ha : ∀ x,0 < a x) (x : s) : 0 < decayingBudget s a x :=
  lt_min (ha x) (inv_pos.mpr (by linarith [norm_nonneg (x:E)]))

theorem nearestSafeRadius_decays_at_infinity {E : Type*} [NormedAddCommGroup E]
    (s : Set E) (a : s → ℝ) (ha : ∀ x,0 < a x) :
    ∀ δ > (0:ℝ), ∃ R : ℝ, 0 < R ∧
      ∀ x : s,R ≤ ‖(x:E)‖ → nearestSafeRadius (decayingBudget s a) x < δ := by
  intro δ hδ
  refine ⟨δ⁻¹,inv_pos.mpr hδ,?_⟩
  intro x hx
  have hp : 0 < 1+‖(x:E)‖ := by linarith [norm_nonneg (x:E)]
  have he : (1+‖(x:E)‖)⁻¹ < δ := by
    rw [inv_lt_comm₀ hp hδ]
    linarith
  have h := nearestSafeRadius_le (decayingBudget s a) (fun y => (decayingBudget_positive s a ha y).le) x
  have hh : decayingBudget s a x ≤ (1+‖(x:E)‖)⁻¹ := min_le_right _ _
  linarith

#print axioms minorant_is_positive
#print axioms minorant_lipschitz
#print axioms nearby_budget_keeps_nearest_candidate
#print axioms nearestSafeRadius_decays_at_infinity
end CannasHarness.Ch06PositiveLipschitzTubeRadius
