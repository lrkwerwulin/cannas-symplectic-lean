import CannasHarness.Chapter28ActualBookCoordinateSquaredDistance
import Mathlib.Analysis.Convex.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
noncomputable section

open Set
namespace CannasHarness.Chapter28ActualBookNearestPointSeparation
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookCoordinateSquaredDistance

variable {n : ℕ}
local notation "K" => Fin n
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "c" => actualBookMomentCoordinates n
local notation "D" => actualBookCoordinateSquaredDistance

/-- Any actual closest point in a convex original Q has the correct
oblique physical period read. Use a positive step in the literal
segment inside Q; no projection theorem or supplied separator. -/
theorem actualBookNearestPoint_support {bookQ : Set V}
    (hConv : Convex ℝ bookQ) (p q : V) (hq : q ∈ bookQ)
    (hMin : IsMinOn (D p) bookQ q) :
    ∀ x ∈ bookQ, x (c (p-q)) ≤ q (c (p-q)) := by
  intro x hx
  apply sub_nonpos.mp
  change (x-q) (c (p-q)) ≤ 0
  let a := (x-q) (c (p-q))
  let b := D x q
  change a ≤ 0
  by_contra! ha
  have hb : 0 ≤ b := actualBookCoordinateSquaredDistance_nonneg x q
  have hb1 : 0 < b+1 := by linarith
  let t := min (1:ℝ) (a/(b+1))
  have ht : 0 < t := lt_min one_pos (div_pos ha hb1)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htb : t*b ≤ a := by
    have hh := (le_div_iff₀ hb1).mp (min_le_right 1 (a/(b+1)))
    change t*(b+1) ≤ a at hh
    nlinarith only [hh,ht.le]
  have hm := mul_le_mul_of_nonneg_left htb ht.le
  have hs : q+t • (x-q) ∈ bookQ :=
    hConv.segment_subset hq hx (by rw [segment_eq_image']; exact ⟨t,⟨ht.le,ht1⟩,rfl⟩)
  have hh := (isMinOn_iff.mp hMin) _ hs
  rw [actualBookCoordinateSquaredDistance_along] at hh
  change D p q ≤ D p q-2*t*a+t^2*b at hh
  nlinarith only [hh,hm,mul_pos ht ha]

/-- For an exterior original p, obtain a genuine nearest point of
the unchanged Q, its literal physical normal vector, and an
explicit strictly positive gap equal to the squared distance. -/
theorem exists_actualBookNearestPoint_strict_separation {bookQ : Set V}
    (hQ : IsCompact bookQ) (hNe : bookQ.Nonempty) (hConv : Convex ℝ bookQ)
    (p : V) (hp : p ∉ bookQ) :
    ∃ q ∈ bookQ, IsMinOn (D p) bookQ q ∧
      (∀ x ∈ bookQ, x (c (p-q)) ≤ q (c (p-q))) ∧
      0 < D p q ∧ p (c (p-q))-q (c (p-q)) = D p q := by
  obtain ⟨q,hq,hMin⟩ := hQ.exists_isMinOn hNe (actualBookCoordinateSquaredDistance_continuous p).continuousOn
  exact ⟨q,hq,hMin,actualBookNearestPoint_support hConv p q hq hMin,
    actualBookCoordinateSquaredDistance_pos (fun hpq ↦ hp (hpq.symm ▸ hq)),
    actualBookCoordinateSquaredDistance_read p q⟩

#print axioms actualBookNearestPoint_support
#print axioms exists_actualBookNearestPoint_strict_separation
end CannasHarness.Chapter28ActualBookNearestPointSeparation
