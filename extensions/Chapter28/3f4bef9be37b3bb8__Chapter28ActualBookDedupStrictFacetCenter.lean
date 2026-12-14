import CannasHarness.Chapter28ActualBookDedupWallDirection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookDedupStrictFacetCenter
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels
open CannasHarness.Chapter28ActualBookDedupWallDirection

variable {n : ℕ}
local notation "K" => Fin n
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "Label" => Z × ℝ
local notation "m" => actualBookPrimitiveOutwardVector
local notation "L" => actualBookFullDedupNormalBounds
local notation "u" => actualBookDedupWallDirection
local notation "atVertex" => actualBookVertexNormalBound

/-- Every label is the actual supporting row at its own originating
true vertex. This forward implication needs no finite-H carrier,
compactness, or previously constructed irredundance. -/
theorem actualBookFullDedupNormalBounds_supports {bookQ : Set V}
    (hV : (bookQ.extremePoints ℝ).Finite) (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone bookQ v.val (B v)) {k : Label}
    (hk : k ∈ L hV B) (x : V) (hx : x ∈ bookQ) : x (realRow k.1) ≤ k.2 := by
  obtain ⟨v,i,rfl⟩ := (mem_actualBookFullDedupNormalBounds hV B k).mp hk
  have hh := (hRad v (x-v.val)).mp
    ⟨1,one_pos,by simpa only [one_smul,add_sub_cancel] using hx⟩ i
  exact sub_nonpos.mp hh

/-- From the actual vertex take a positive step to the interior
of the actual selected wall, strict at the same time for every
other true deduplicated row. The point still belongs to the original
Q; no preselected irredundant presentation or strict point is input. -/
theorem actualBookDedupVertexRow_has_strictFacetCenter {bookQ : Set V}
    (hV : (bookQ.extremePoints ℝ).Finite) (hConv : Convex ℝ bookQ)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone bookQ v.val (B v))
    (v : ↥(bookQ.extremePoints ℝ)) (i : K) :
    ∃ t : ℝ, 0 < t ∧
      let y := v.val+t • u (B v) i
      let k := atVertex B v i
      y ∈ bookQ ∧ y (realRow k.1) = k.2 ∧
      ∀ j ∈ L hV B, j ≠ k → y (realRow j.1) < j.2 := by
  let q := v.val
  let h := u (B v) i
  have hq : q ∈ bookQ := extremePoints_subset v.property
  have hReads (k : K) : h (m (B v) k) ≤ 0 := by
    change u (B v) i (m (B v) k) ≤ 0
    rw [actualBookDedupWallDirection_read]
    by_cases hk : k=i <;> simp [hk]
  obtain ⟨s,hs,hsQ⟩ := (hRad v h).mpr hReads
  let t := s/2
  have ht : 0 < t := half_pos hs
  let y := q+t • h
  have hY : y ∈ bookQ := by
    apply hConv.segment_subset hq hsQ
    rw [segment_eq_image']
    refine ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
    change q+(1/2 : ℝ) • (q+s • h-q) = q+t • h
    have hScalar : (1/2 : ℝ)*s = t := by dsimp [t]; ring
    rw [add_sub_cancel_left,smul_smul,hScalar]
  refine ⟨t,ht,hY,?_,?_⟩
  · change q (m (B v) i)+t*(u (B v) i (m (B v) i)) = q (m (B v) i)
    rw [actualBookDedupWallDirection_read,if_pos rfl,mul_zero,add_zero]
  · intro j hj hne
    have hSupp (x : V) (hx : x∈bookQ) : x (realRow j.1) ≤ j.2 :=
      actualBookFullDedupNormalBounds_supports hV B hRad hj x hx
    have hv := hSupp q hq
    change q (realRow j.1)+t*h (realRow j.1) < j.2
    by_cases hEq : q (realRow j.1) = j.2
    · have hDir := actualBookDedupWallDirection_strict_other_tight hV B v (hRad v) i j hj hne hSupp hEq
      change h (realRow j.1) < 0 at hDir
      linarith only [hEq,mul_neg_of_pos_of_neg ht hDir]
    · have hEnd := hSupp (q+s • h) hsQ
      change q (realRow j.1)+s*h (realRow j.1) ≤ j.2 at hEnd
      have hStrict := lt_of_le_of_ne hv hEq
      dsimp [t]
      linarith only [hEnd,hStrict]

#print axioms actualBookFullDedupNormalBounds_supports
#print axioms actualBookDedupVertexRow_has_strictFacetCenter
end CannasHarness.Chapter28ActualBookDedupStrictFacetCenter
