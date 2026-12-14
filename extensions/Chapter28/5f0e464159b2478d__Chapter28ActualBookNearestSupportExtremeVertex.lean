import CannasHarness.Chapter28ActualBookNearestPointSeparation
import CannasHarness.Chapter28ActualBookVertexInActiveFace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
noncomputable section

open Set
namespace CannasHarness.Chapter28ActualBookNearestSupportExtremeVertex
open CannasHarness.Chapter28ActualBookVertexInActiveFace
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookCoordinateSquaredDistance
open CannasHarness.Chapter28ActualBookNearestPointSeparation

variable {n : ℕ}
local notation "K" => Fin n
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "c" => actualBookMomentCoordinates n
local notation "D" => actualBookCoordinateSquaredDistance

/-- A true vertex of the actual compact support face, without
using a convex-hull-of-extreme-points or a finite V/H theorem. -/
theorem actualBookCompactRealRead_maximizingVertex {bookQ : Set V}
    (hQ : IsCompact bookQ) (hNe : bookQ.Nonempty) (ν : R) :
    ∃ v ∈ bookQ.extremePoints ℝ, ∀ x ∈ bookQ, x ν ≤ v ν := by
  let f : V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ν
  obtain ⟨a,ha,hMax⟩ := hQ.exists_isMaxOn hNe f.continuous.continuousOn
  let F : Set V := bookQ ∩ {x | f x = f a}
  have hCF : IsCompact F := hQ.inter_right (isClosed_eq f.continuous continuous_const)
  have hFace : IsExtreme ℝ bookQ F := by
    refine ⟨inter_subset_left,?_⟩
    rintro x hx y hy z hz ⟨b,d,hb,hd,hbd,rfl⟩
    refine ⟨hx,?_⟩
    have he : f (b • x+d • y) = f a := hz.2
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
    by_contra hn
    have hB := mul_lt_mul_of_pos_left (lt_of_le_of_ne ((isMaxOn_iff.mp hMax) x hx) hn) hb
    have hD := mul_le_mul_of_nonneg_left ((isMaxOn_iff.mp hMax) y hy) hd.le
    have hLt : b*f x+d*f y < f a := calc
      _ < b*f a+d*f a := add_lt_add_of_lt_of_le hB hD
      _ = _ := by rw [←add_mul,hbd,one_mul]
    exact hLt.ne he
  obtain ⟨v,hv⟩ := exists_extremePoint_of_actualBookCompact F hCF ⟨a,ha,rfl⟩
  have hvF := extremePoints_subset hv
  refine ⟨v,hFace.extremePoints_subset_extremePoints hv,fun x hx ↦ ?_⟩
  change f x ≤ f v
  rw [hvF.2]
  exact (isMaxOn_iff.mp hMax) x hx

/-- Keep the actual nearest point and original displacement normal
while replacing its maximum evaluation by one at a true original
vertex of the same support face, with exactly the same strict gap. -/
theorem exists_actualBookNearestSupport_extremeVertex {bookQ : Set V}
    (hQ : IsCompact bookQ) (hNe : bookQ.Nonempty) (hConv : Convex ℝ bookQ)
    (p : V) (hp : p ∉ bookQ) :
    ∃ q ∈ bookQ, IsMinOn (D p) bookQ q ∧
      ∃ v : ↥(bookQ.extremePoints ℝ),
        (∀ x ∈ bookQ, x (c (p-q)) ≤ v.val (c (p-q))) ∧
        v.val (c (p-q)) = q (c (p-q)) ∧
        0 < D p q ∧ (p-v.val) (c (p-q)) = D p q := by
  obtain ⟨q,hq,hMin,hSupport,hPos,hGap⟩ :=
    exists_actualBookNearestPoint_strict_separation hQ hNe hConv p hp
  obtain ⟨v,hv,hMax⟩ := actualBookCompactRealRead_maximizingVertex hQ hNe (c (p-q))
  have hvq := (hSupport v (extremePoints_subset hv)).antisymm (hMax q hq)
  refine ⟨q,hq,hMin,⟨v,hv⟩,hMax,hvq,hPos,?_⟩
  change p (c (p-q))-v (c (p-q)) = D p q
  rw [hvq]
  exact hGap

#print axioms actualBookCompactRealRead_maximizingVertex
#print axioms exists_actualBookNearestSupport_extremeVertex
end CannasHarness.Chapter28ActualBookNearestSupportExtremeVertex
