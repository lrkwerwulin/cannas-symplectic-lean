import CannasHarness.Chapter28ActualBookCovectorEdgeDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookCoordinateSquaredDistance
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality

variable {n : ℕ}
local notation "K" => Fin n
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "c" => actualBookMomentCoordinates n

/-- The literal original covector evaluation on a real period
vector is the finite coordinate pairing, also for noninteger periods. -/
theorem actualBookCovector_eval_real_coordinate_pairing (x : V) (w : R) :
    x w = ∑ i : K, c x i * w i := by
  classical
  have hBasis : (∑ i : K, w i • Pi.basisFun ℝ K i) = w := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ K).sum_repr w
  calc
    x w = x (∑ i : K, w i • Pi.basisFun ℝ K i) := congrArg x hBasis.symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,←actualBookMomentCoordinates_eval,smul_eq_mul,mul_comm]

/-- Squared distance from the actual exterior covector to a point
in the same original physical covector carrier. It is computed using
the already fixed book coordinate reads, not a substitute polytope. -/
def actualBookCoordinateSquaredDistance (p x : V) : ℝ :=
  ∑ i : K, (c (p-x) i)^2

local notation "D" => actualBookCoordinateSquaredDistance

theorem actualBookCoordinateSquaredDistance_continuous (p : V) :
    Continuous (D p) := by
  unfold actualBookCoordinateSquaredDistance
  exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp
    ((c).continuous.comp (continuous_const.sub continuous_id))).pow _

theorem actualBookCoordinateSquaredDistance_nonneg (p x : V) : 0 ≤ D p x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem actualBookCoordinateSquaredDistance_pos {p x : V} (hne : p ≠ x) : 0 < D p x := by
  by_contra! h
  have hZ : D p x = 0 := h.antisymm (actualBookCoordinateSquaredDistance_nonneg p x)
  have hCoord : c (p-x) = 0 := by
    funext i
    change c (p-x) i = 0
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      sq_nonneg (c (p-x) j))).mp hZ i (Finset.mem_univ i))
  have h0 : p-x = 0 := (c).injective (hCoord.trans (map_zero c).symm)
  exact hne (sub_eq_zero.mp h0)

theorem actualBookCoordinateSquaredDistance_read (p x : V) : (p-x) (c (p-x)) = D p x := by
  rw [actualBookCovector_eval_real_coordinate_pairing,actualBookCoordinateSquaredDistance]
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- The exact segment expansion. In particular its linear coefficient
is the physical directional read of the actual displacement x-q
on the original vector represented by p-q, with the negative sign. -/
theorem actualBookCoordinateSquaredDistance_along (p q x : V) (t : ℝ) :
    D p (q+t • (x-q)) = D p q - 2*t*((x-q) (c (p-q))) + t^2*D x q := by
  have he : p-(q+t • (x-q)) = (p-q)-t • (x-q) := by abel
  rw [actualBookCovector_eval_real_coordinate_pairing (x-q) (c (p-q))]
  unfold actualBookCoordinateSquaredDistance
  rw [he,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms actualBookCovector_eval_real_coordinate_pairing
#print axioms actualBookCoordinateSquaredDistance_pos
#print axioms actualBookCoordinateSquaredDistance_along
end CannasHarness.Chapter28ActualBookCoordinateSquaredDistance
