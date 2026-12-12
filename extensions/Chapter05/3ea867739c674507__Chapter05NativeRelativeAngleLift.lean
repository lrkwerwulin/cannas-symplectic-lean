import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Path

/-! A jointly continuous real angle lift relative to the first endpoint
of a family of circle paths. Truncate a sufficiently fine uniform grid
at the actual time, lift each small increment in the same genuine local
angle chart, and sum. No generalized lifting module is imported or
rebuilt, and no discontinuous choice of initial angle is made. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeRelativeAngleLift
open Set Function Topology Metric unitInterval
open scoped BigOperators
abbrev TurnCircle := AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def angleSeam : TurnCircle := ((-1 / 2 : ℝ) : TurnCircle)

def localTurn (u : TurnCircle) : ℝ :=
  ((AddCircle.equivIco (1 : ℝ) (-1 / 2) u) : ℝ)

theorem coe_localTurn (u : TurnCircle) : ((localTurn u : ℝ) : TurnCircle) = u :=
  AddCircle.coe_equivIco

@[simp] theorem localTurn_zero : localTurn 0 = 0 := by
  change ((AddCircle.equivIco (1 : ℝ) (-1 / 2) ((0 : ℝ) : TurnCircle)) : ℝ) = 0
  rw [AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (-1 / 2)) (by norm_num)]

private theorem localTurn_contAt {u : TurnCircle} (hu : u ≠ angleSeam) :
    ContinuousAt localTurn u :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco (1 : ℝ) (-1 / 2) hu)

private theorem seam_ne_zero : angleSeam ≠ 0 := by
  intro h
  have hh : ((-1 / 2 : ℝ) : TurnCircle) = ((0 : ℝ) : TurnCircle) := h
  have h1 : (-1 / 2 : ℝ) ∈ Ico (-1 / 2) ((-1 / 2) + 1) := by norm_num
  have h2 : (0 : ℝ) ∈ Ico (-1 / 2) ((-1 / 2) + 1) := by norm_num
  have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) h1 h2).mp hh
  norm_num at h3

def angleGrid (n i : ℕ) : I := projIcc 0 1 zero_le_one ((i : ℝ) / (n : ℝ))

@[simp] theorem angleGrid_zero (n : ℕ) : angleGrid n 0 = 0 := by
  simp [angleGrid]

theorem angleGrid_right (n : ℕ) (hn : 0 < n) : angleGrid n n = 1 := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [angleGrid, hnr]

private theorem angleGrid_val {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (angleGrid n i : ℝ) = (i : ℝ) / (n : ℝ) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hir : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  change (projIcc 0 1 zero_le_one ((i : ℝ) / (n : ℝ)) : ℝ) = _
  rw [projIcc_of_mem _ (show (i : ℝ) / n ∈ Icc 0 1 from
    ⟨div_nonneg hi0 hnr.le, (div_le_one hnr).mpr hir⟩)]

private theorem grid_min_dist {n i : ℕ} (hn : 0 < n) (hi : i < n) (s : I) :
    dist (min (angleGrid n (i + 1)) s) (min (angleGrid n i) s) ≤ 1 / (n : ℝ) := by
  have hg₁ := angleGrid_val hn hi.le
  have hg₂ := angleGrid_val hn (Nat.succ_le_of_lt hi)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) hnr.le
  rw [Subtype.dist_eq, Real.dist_eq]
  change |min (angleGrid n (i + 1) : ℝ) (s : ℝ) - min (angleGrid n i : ℝ) (s : ℝ)| ≤ _
  rw [hg₁, hg₂, abs_of_nonneg (sub_nonneg.mpr (min_le_min_right _ hr))]
  have hd : ((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n = 1 / (n : ℝ) := by
    push_cast
    ring
  rw [← hd]
  rcases le_total (s : ℝ) ((i : ℝ) / n) with h | h
  · rw [min_eq_right (h.trans hr), min_eq_right h]
    linarith
  · rw [min_eq_left h]
    linarith [min_le_left (((i + 1 : ℕ) : ℝ) / n) (s : ℝ)]

def cutAngleValue (C : C(I × I, TurnCircle)) (n i : ℕ) (v : I × I) : TurnCircle :=
  C (v.1, min (angleGrid n i) v.2)

def angleIncrement (C : C(I × I, TurnCircle)) (n i : ℕ) (v : I × I) : TurnCircle :=
  cutAngleValue C n (i + 1) v - cutAngleValue C n i v

def sumLift (C : C(I × I, TurnCircle)) (n k : ℕ) (v : I × I) : ℝ :=
  ∑ i ∈ Finset.range k, localTurn (angleIncrement C n i v)

private theorem continuous_cutAngleValue (C : C(I × I, TurnCircle)) (n i : ℕ) :
    Continuous (cutAngleValue C n i) :=
  C.continuous.comp (continuous_fst.prodMk (continuous_const.min continuous_snd))

private theorem continuous_angleIncrement (C : C(I × I, TurnCircle)) (n i : ℕ) :
    Continuous (angleIncrement C n i) :=
  (continuous_cutAngleValue C n (i + 1)).sub (continuous_cutAngleValue C n i)

private theorem large_grid_avoids_seam (C : C(I × I, TurnCircle)) :
    ∃ n : ℕ, 0 < n ∧ ∀ i < n, ∀ v : I × I, angleIncrement C n i v ≠ angleSeam := by
  have hse : 0 < dist angleSeam (0 : TurnCircle) := dist_pos.mpr seam_ne_zero
  obtain ⟨δ, hδ, hC⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous C.continuous) _ hse
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (1 / δ))
  have hnr : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : 0 < n := by exact_mod_cast hnr
  have hδn : 1 / (n : ℝ) < δ := by
    apply (div_lt_iff₀ hnr).mpr
    have hh := (div_lt_iff₀ hδ).mp ((le_max_right 0 (1 / δ)).trans_lt hn)
    simpa only [mul_comm] using hh
  refine ⟨n, hn0, ?_⟩
  intro i hi v h
  have hdist : dist (v.1, min (angleGrid n (i + 1)) v.2) (v.1, min (angleGrid n i) v.2) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (grid_min_dist hn0 hi v.2).trans_lt hδn
  have hD := hC hdist
  change dist (cutAngleValue C n (i + 1) v) (cutAngleValue C n i v) < dist angleSeam 0 at hD
  rw [dist_eq_norm, show cutAngleValue C n (i + 1) v - cutAngleValue C n i v = angleSeam from h,
    dist_zero_right] at hD
  exact lt_irrefl _ hD

private theorem coe_sumLift (C : C(I × I, TurnCircle)) (n k : ℕ) (v : I × I) :
    ((sumLift C n k v : ℝ) : TurnCircle) = cutAngleValue C n k v - cutAngleValue C n 0 v := by
  induction k with
  | zero => simp [sumLift]
  | succ k ih =>
    change (((∑ i ∈ Finset.range (k + 1), localTurn (angleIncrement C n i v)) : ℝ) :
      TurnCircle) = _
    rw [Finset.sum_range_succ, AddCircle.coe_add, show
      (((∑ i ∈ Finset.range k, localTurn (angleIncrement C n i v)) : ℝ) : TurnCircle) =
      cutAngleValue C n k v - cutAngleValue C n 0 v from ih, coe_localTurn]
    unfold angleIncrement
    abel

/-- The genuine relative continuous real lift of a family of angular
paths. Circle values are measured from the varying initial circle value
while the real initial angle is fixed equal to zero. -/
theorem relative_angle_family_lift (C : C(I × I, TurnCircle)) :
    ∃ L : C(I × I, ℝ), (∀ t, L (t, 0) = 0) ∧
      (∀ t s, ((L (t, s) : ℝ) : TurnCircle) = C (t, s) - C (t, 0)) := by
  obtain ⟨n, hn, hseam⟩ := large_grid_avoids_seam C
  have hc : Continuous (sumLift C n n) := by
    apply continuous_finsetSum
    intro i hi
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (localTurn_contAt (hseam i (Finset.mem_range.mp hi) v)).comp
      (continuous_angleIncrement C n i).continuousAt
  refine ⟨⟨sumLift C n n, hc⟩, ?_, ?_⟩
  · intro t
    change sumLift C n n (t, 0) = 0
    have hg (i : ℕ) : min (angleGrid n i) (0 : I) = 0 := min_eq_right (angleGrid n i).2.1
    simp only [sumLift, angleIncrement, cutAngleValue, hg, sub_self, localTurn_zero, Finset.sum_const_zero]
  · intro t s
    change ((sumLift C n n (t, s) : ℝ) : TurnCircle) = _
    rw [coe_sumLift]
    simp [cutAngleValue, angleGrid_right n hn, min_eq_right (show s ≤ (1 : I) from s.2.2)]

#print axioms coe_localTurn
#print axioms relative_angle_family_lift
end CannasHarness.Ch05NativeRelativeAngleLift
