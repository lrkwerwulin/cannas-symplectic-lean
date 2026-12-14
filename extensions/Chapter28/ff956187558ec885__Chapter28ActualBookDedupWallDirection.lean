import CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookDedupWallDirection
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookNearestMarkedRow
open CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels

variable {n : ℕ}
local notation "K" => Fin n
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "Label" => Z × ℝ
local notation "e" => actualBookIntegralEdgeCovector
local notation "m" => actualBookPrimitiveOutwardVector
local notation "w" => actualBookMarkedNormalCoefficient
local notation "L" => actualBookFullDedupNormalBounds
local notation "atVertex" => actualBookVertexNormalBound

/-- Move inward in every actual edge coordinate except one. The
excluded coordinate is the physical facet that is kept tight. -/
def actualBookDedupWallDirection (B : Basis K ℤ Z) (i : K) : V :=
  ∑ j ∈ (Finset.univ : Finset K).erase i, e B j

local notation "u" => actualBookDedupWallDirection

private theorem read_inward (B : Basis K ℤ Z) (i j : K) :
    e B i (m B j) = -(if i=j then (1 : ℝ) else 0) :=
  actualBookIntegralEdge_outward_pairing B i j

theorem actualBookDedupWallDirection_read (B : Basis K ℤ Z) (i k : K) :
    u B i (m B k) = if k=i then 0 else -1 := by
  unfold actualBookDedupWallDirection
  simp only [sum_apply]
  by_cases hk : k = i
  · subst k
    rw [if_pos rfl]
    apply Finset.sum_eq_zero
    intro j hj
    rw [read_inward,if_neg (Finset.ne_of_mem_erase hj),neg_zero]
  · rw [if_neg hk,Finset.sum_eq_single k]
    · rw [read_inward,if_pos rfl]
    · intro j _ h
      rw [read_inward,if_neg h,neg_zero]
    · intro hn
      exact (hn (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)).elim

private theorem real_row_ne_zero_of_unit_readout (a : Z) (hA : HasUnitReadout a) :
    realRow a ≠ 0 := by
  intro he
  obtain ⟨d,hd⟩ := hA
  have hz (k : K) : a k = 0 := by
    apply Int.cast_injective (α:=ℝ)
    have h := congrFun he k
    simpa only [realRow,Pi.zero_apply,Int.cast_zero] using h
  simp [hz] at hd

/-- A different genuine label tight at the same vertex has a
strictly negative read in the wall direction. If only the retained
coordinate could contribute, the real normal is a positive
multiple of the retained primitive row. Integral unit readouts
and the actual common height then force equality of both labels. -/
theorem actualBookDedupWallDirection_strict_other_tight {bookQ : Set V}
    (hV : (bookQ.extremePoints ℝ).Finite)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (v : ↥(bookQ.extremePoints ℝ)) (hRad : ActualBookLiteralSignedRadialCone bookQ v.val (B v))
    (i : K) (k : Label) (hk : k ∈ L hV B) (hne : k ≠ atVertex B v i)
    (hQsupport : ∀ x ∈ bookQ, x (realRow k.1) ≤ k.2)
    (hTight : v.val (realRow k.1) = k.2) : u (B v) i (realRow k.1) < 0 := by
  let ν := realRow k.1
  have hMax : ∀ x ∈ bookQ, x ν ≤ v.val ν := fun x hx ↦ hTight.symm ▸ hQsupport x hx
  have hNonneg := actualBookMarkedNormalCoefficient_nonneg (B v) hRad ν hMax
  have hSlot : ∃ j : K, j ≠ i ∧ 0 < w (B v) ν j := by
    by_contra hn
    have hZero (j : K) (hj : j≠i) : w (B v) ν j = 0 := by
      apply le_antisymm _ (hNonneg j)
      by_contra! hp
      exact hn ⟨j,hj,hp⟩
    have hEval (d : V) : d ν = w (B v) ν i * d (m (B v) i) := by
      calc
        _ = ∑ j : K, w (B v) ν j * d (m (B v) j) :=
          actualBookMarkedNormalEvaluation (B v) ν d
        _ = _ := Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [hZero j hj,zero_mul]) (by simp)
    let a := actualIntegerOutwardBasis (B v) i
    have hScale : realRow k.1 = w (B v) ν i • realRow a := by
      funext j
      exact hEval (ContinuousLinearMap.proj j)
    have hRead := actualBookFullDedupNormalBounds_unit_readout hV B k hk
    have hPos : 0 < w (B v) ν i := by
      apply lt_of_le_of_ne (hNonneg i)
      intro hz
      rw [←hz,zero_smul] at hScale
      exact real_row_ne_zero_of_unit_readout k.1 hRead hScale
    have ha : atVertex B v i ∈ L hV B :=
      (mem_actualBookFullDedupNormalBounds hV B _).mpr ⟨v,i,rfl⟩
    have hA : HasUnitReadout a :=
      actualBookFullDedupNormalBounds_unit_readout hV B _ ha
    obtain ⟨_,hRow⟩ := actualPrimitiveRows_positive_real_scale_is_one a k.1 _ hPos hA hRead hScale
    apply hne
    refine Prod.ext hRow ?_
    change k.2 = v.val (m (B v) i)
    rw [←hTight,hRow]
    rfl
  obtain ⟨j,hji,hjP⟩ := hSlot
  unfold actualBookDedupWallDirection
  simp only [sum_apply]
  have hlt : (∑ k' ∈ (Finset.univ : Finset K).erase i, e (B v) k' ν) <
      ∑ _k' ∈ (Finset.univ : Finset K).erase i, (0 : ℝ) :=
    Finset.sum_lt_sum (fun k' _ ↦ neg_nonneg.mp (hNonneg k'))
      ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩,neg_pos.mp hjP⟩
  simpa only [Finset.sum_const_zero,ν] using hlt

#print axioms actualBookDedupWallDirection_read
#print axioms actualBookDedupWallDirection_strict_other_tight
end CannasHarness.Chapter28ActualBookDedupWallDirection
