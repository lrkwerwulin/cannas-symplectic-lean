import CannasHarness.Chapter28ActualBookNearestSupportExtremeVertex
import CannasHarness.Chapter28ActualBookSignedRadialBallMark

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookNearestMarkedRow
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookCoordinateSquaredDistance
open CannasHarness.Chapter28ActualBookNearestSupportExtremeVertex
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookSignedRadialBallMark

variable {n : ℕ}
local notation "K" => Fin n
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "c" => actualBookMomentCoordinates n
local notation "D" => actualBookCoordinateSquaredDistance
local notation "m" => actualBookPrimitiveOutwardVector
local notation "e" => actualBookIntegralEdgeCovector

/-- Coefficients of the real support normal in the true original
primitive outward basis. Inward edge evaluation fixes the sign. -/
def actualBookMarkedNormalCoefficient (B : Basis K ℤ Z) (ν : R) (i : K) : ℝ :=
  -(e B i ν)

local notation "w" => actualBookMarkedNormalCoefficient

theorem actualBookMarkedNormalEvaluation (B : Basis K ℤ Z) (ν : R) (d : V) :
    d ν = ∑ i : K, w B ν i * d (m B i) := by
  conv_lhs => rw [←actualBookSignedEdgeExpansion B d]
  simp only [sum_apply,smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold actualBookMarkedNormalCoefficient
  ring

/-- The input is a genuine signed radial property at this vertex
on the unchanged set. A support normal from the original read is
then a nonnegative combination of its actual outward normals. -/
theorem actualBookMarkedNormalCoefficient_nonneg {bookQ : Set V} {v : V}
    (B : Basis K ℤ Z) (hRad : ActualBookLiteralSignedRadialCone bookQ v B)
    (ν : R) (hMax : ∀ x ∈ bookQ, x ν ≤ v ν) :
    ∀ i, 0 ≤ w B ν i := by
  intro i
  have hr := (hRad (e B i)).mpr (fun j ↦ by
    change e B i (actualIntegerVectorCast (actualIntegerOutwardBasis B j)) ≤ 0
    rw [actualBookIntegralEdge_outward_pairing]
    by_cases hij : i=j <;> simp [hij])
  obtain ⟨s,hs,hsQ⟩ := hr
  have he := hMax (v+s • e B i) hsQ
  change v ν+s*e B i ν ≤ v ν at he
  change 0 ≤ -(e B i ν)
  by_contra! h
  have hp : 0 < e B i ν := by linarith
  linarith only [he,mul_pos hs hp]

/-- An original exterior covector violates a literal integer row
of a true vertex on the true nearest-point support. The decomposition
is quantitative: the total weighted signed violations is precisely
the square distance, and a positive-weight row witnesses violation.
No chosen halfspace presentation is assumed. -/
theorem exists_actualBookNearestSupport_violatedOriginalRow {bookQ : Set V}
    (hQ : IsCompact bookQ) (hNe : bookQ.Nonempty) (hConv : Convex ℝ bookQ)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone bookQ v.val (B v))
    (p : V) (hp : p ∉ bookQ) :
    ∃ q ∈ bookQ, IsMinOn (D p) bookQ q ∧
      ∃ v : ↥(bookQ.extremePoints ℝ),
        let ν := c (p-q)
        (∀ x ∈ bookQ, x ν ≤ v.val ν) ∧
        (∀ i, 0 ≤ w (B v) ν i) ∧
        (∑ i : K, w (B v) ν i * (p-v.val) (m (B v) i)) = D p q ∧
        ∃ i : K, 0 < w (B v) ν i ∧ v.val (m (B v) i) < p (m (B v) i) := by
  obtain ⟨q,hq,hMin,v,hMax,_,hPos,hGap⟩ :=
    exists_actualBookNearestSupport_extremeVertex hQ hNe hConv p hp
  let ν := c (p-q)
  have hNonneg := actualBookMarkedNormalCoefficient_nonneg (B v) (hRad v) ν hMax
  have hSum : (∑ i : K, w (B v) ν i * (p-v.val) (m (B v) i)) = D p q :=
    (actualBookMarkedNormalEvaluation (B v) ν (p-v.val)).symm.trans hGap
  refine ⟨q,hq,hMin,v,hMax,hNonneg,hSum,?_⟩
  have hViolate : ∃ i : K, 0 < w (B v) ν i * (p-v.val) (m (B v) i) := by
    by_contra! hNot
    have h := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) ↦ hNot i)
    rw [hSum] at h
    exact (not_lt_of_ge h) hPos
  obtain ⟨i,hi⟩ := hViolate
  refine ⟨i,lt_of_le_of_ne (hNonneg i) ?_,sub_pos.mp ?_⟩
  · intro h
    rw [←h,zero_mul] at hi
    exact (lt_irrefl _) hi
  · by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hNonneg i) h)) hi

/-- All true original vertex reads recover the exact compact
convex Q under its literal signed radial hypotheses. No finiteness
assumption is needed for this pointwise statement or witness. -/
theorem actualBookCompactConvex_mem_iff_originalVertexRows {bookQ : Set V}
    (hQ : IsCompact bookQ) (hNe : bookQ.Nonempty) (hConv : Convex ℝ bookQ)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone bookQ v.val (B v))
    (p : V) :
    p ∈ bookQ ↔ ∀ (v : ↥(bookQ.extremePoints ℝ)) (i : K),
      p (m (B v) i) ≤ v.val (m (B v) i) := by
  constructor
  · intro hp v i
    apply sub_nonpos.mp
    exact ((hRad v (p-v.val)).mp
      ⟨1,one_pos,by simpa only [one_smul,add_sub_cancel] using hp⟩) i
  · intro h
    by_contra hp
    obtain ⟨q,_,_,v,_,_,_,i,_,he⟩ :=
      exists_actualBookNearestSupport_violatedOriginalRow hQ hNe hConv B hRad p hp
    exact (not_lt_of_ge (h v i)) (he : v.val (m (B v) i) < p (m (B v) i))

#print axioms actualBookMarkedNormalEvaluation
#print axioms actualBookMarkedNormalCoefficient_nonneg
#print axioms exists_actualBookNearestSupport_violatedOriginalRow
#print axioms actualBookCompactConvex_mem_iff_originalVertexRows
end CannasHarness.Chapter28ActualBookNearestMarkedRow
