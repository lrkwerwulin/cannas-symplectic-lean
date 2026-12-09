import CannasHarness.CodexAIGCChapter27QuadraticOppositeSlice
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
set_option warningAsError true
open Set

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem positiveSide_empty_of_subsingleton [Subsingleton E] {rp rm t : ℝ}
    (ht : 0 < t) : boxSlice (E := E) (F := F) rp rm t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have eqn : ‖p.1‖^2 - ‖p.2‖^2 = t := hp.2.2
  have hz : p.1 = 0 := Subsingleton.elim _ _
  rw [hz,norm_zero] at eqn
  nlinarith only [eqn, ht, sq_nonneg ‖p.2‖]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem negativeSide_empty_of_subsingleton [Subsingleton F] {rp rm t : ℝ}
    (ht : t < 0) : boxSlice (E := E) (F := F) rp rm t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have eqn : ‖p.1‖^2 - ‖p.2‖^2 = t := hp.2.2
  have hz : p.2 = 0 := Subsingleton.elim _ _
  rw [hz,norm_zero] at eqn
  nlinarith only [eqn, ht, sq_nonneg ‖p.1‖]

theorem positiveSide_pathConnected_of_rank {rp rm t : ℝ}
    (hd : 1 < Module.rank ℝ E) (ht : 0 < t) (hrp : 0 < rp) (hrm : 0 < rm)
    (htr : t < rp^2) : IsPathConnected (boxSlice (E := E) (F := F) rp rm t) :=
  positiveSlice_pathConnected_of_sphere ht ((Real.sqrt_lt ht.le hrp.le).2 htr) hrm
    (isPathConnected_sphere hd 0 (Real.sqrt_nonneg _))

theorem negativeSide_pathConnected_of_rank {rp rm t : ℝ}
    (hd : 1 < Module.rank ℝ F) (ht : t < 0) (hrp : 0 < rp) (hrm : 0 < rm)
    (htr : -(rm^2) < t) : IsPathConnected (boxSlice (E := E) (F := F) rp rm t) :=
  negativeSlice_pathConnected_of_sphere ht hrp
    ((Real.sqrt_lt (neg_nonneg.mpr ht.le) hrm.le).2 (by linarith only [htr]))
    (isPathConnected_sphere hd 0 (Real.sqrt_nonneg _))

end CannasHarness.Smooth.Ch27QuadraticSlice
