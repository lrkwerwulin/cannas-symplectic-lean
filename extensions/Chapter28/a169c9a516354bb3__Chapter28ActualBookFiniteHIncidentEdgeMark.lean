import CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
import CannasHarness.Chapter28ActualBookFiniteActiveExtremeDirection
import CannasHarness.Chapter28ActualBookSignedEdgeSimplex

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookFiniteActiveRadial
open CannasHarness.Chapter28ActualBookFiniteActiveExtremeDirection
open CannasHarness.Chapter28ActualBookFiniteActiveRayFace
open CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "C" => actualBookActiveDirectionCone
local notation "E" => ActualBookWholeIncidentEdge
local notation "m" => actualBookPrimitiveOutwardVector
local notation "e" => actualBookIntegralEdgeCovector

/-- Testing any real covector functional on all whole incident
edges is sufficient to test it on the literal finite active cone.
No chosen edge list or supplied cone generators are assumed here. -/
theorem actualBookFiniteActive_support_iff_wholeIncidentEdges {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (hQ : IsCompact bookQ)
    (q : V) (hq : q ∈ bookQ.extremePoints ℝ) (f : V →L[ℝ] ℝ) :
    (∀ d ∈ C A q, f d ≤ 0) ↔
      ∀ edge, E bookQ q edge → ∀ x ∈ edge, f (x-q) ≤ 0 := by
  have hqQ : q ∈ bookQ := extremePoints_subset hq
  constructor
  · intro h edge hEdge x hx
    exact h (x-q) (actualBookFiniteActive_displacement A hqQ (hEdge.1.subset hx))
  · intro h d hd
    by_contra! hBad
    obtain ⟨u,hu,hF⟩ := exists_actualBookActiveSection_extreme_positive A q hq f d hd hBad
    obtain ⟨s,hs,hSeg,hEdge,_,_⟩ :=
      actualBookFiniteActiveExtremeDirection_wholeEdge A hQ q u hq hu
    have hAt := h _ hEdge (q+s • u) (hSeg.symm ▸ right_mem_segment ℝ q (q+s • u))
    rw [add_sub_cancel_left,map_smul,smul_eq_mul] at hAt
    exact (not_lt_of_ge hAt) (mul_pos hs hF)

/-- The marked list is the *entire* set of geometrically defined
whole incident edges at q; both implications are required. The
actual inward primitive directions come from one ambient integral
basis and the positive lengths have the literal original scale. -/
def ActualBookFiniteHCompleteIntegerIncidence (bookQ : Set V) (q : V)
    (B : Basis K ℤ Z) (len : K → ℝ) : Prop :=
  (∀ i, 0 < len i) ∧
  ∀ edge : Set V, E bookQ q edge ↔ ∃ i : K, edge = segment ℝ q (q+len i • e B i)

theorem actualBookFiniteH_completeIntegerIncidence_endpoints {bookQ : Set V}
    {q : V} {B : Basis K ℤ Z} {len : K → ℝ}
    (hEdges : ActualBookFiniteHCompleteIntegerIncidence bookQ q B len) (i : K) :
    q+len i • e B i ∈ bookQ := by
  let p := q+len i • e B i
  have he := (hEdges.2 (segment ℝ q p)).mpr ⟨i,rfl⟩
  exact he.1.subset (right_mem_segment ℝ q p)

/-- The actual compact finite-H cone is exactly the set of
inequalities of the signed dual integral basis of all actual edges.
The forward implication uses its own whole extreme segment, not a
finite-V cone certificate or a supplied local orthant. -/
theorem actualBookFiniteH_activeCone_eq_integralEdgeReads {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (hQ : IsCompact bookQ)
    (q : V) (hq : q ∈ bookQ.extremePoints ℝ)
    (B : Basis K ℤ Z) (len : K → ℝ)
    (hEdges : ActualBookFiniteHCompleteIntegerIncidence bookQ q B len) (d : V) :
    d ∈ C A q ↔ ∀ i : K, d (m B i) ≤ 0 := by
  have hqQ : q ∈ bookQ := extremePoints_subset hq
  constructor
  · intro hd i
    let f : V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (m B i)
    apply ((actualBookFiniteActive_support_iff_wholeIncidentEdges A hQ q hq f).mpr ?_) d hd
    intro edge hEdge x hx
    obtain ⟨j,rfl⟩ := (hEdges.2 edge).mp hEdge
    rw [segment_eq_image'] at hx
    obtain ⟨s,hs,he⟩ := hx
    change q+s • (q+len j • e B j-q) = x at he
    rw [add_sub_cancel_left] at he
    rw [←he,add_sub_cancel_left]
    have hj : e B j (m B i) ≤ 0 := by
      change e B j (actualIntegerVectorCast (actualIntegerOutwardBasis B i)) ≤ 0
      rw [actualBookIntegralEdge_outward_pairing]
      by_cases hij : j=i <;> simp [hij]
    change s * (len j * e B j (m B i)) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hs.1
      (mul_nonpos_of_nonneg_of_nonpos (hEdges.1 j).le hj)
  · intro hd
    have hDir (i : K) : e B i ∈ C A q :=
      (actualBookActiveRadial_iff_positiveStep A q hqQ _).mpr
        ⟨len i,hEdges.1 i,actualBookFiniteH_completeIntegerIncidence_endpoints hEdges i⟩
    rw [←actualBookSignedEdgeExpansion B d]
    intro j hj
    change (∑ i : K, (-d (m B i)) • e B i) (realRow (A.rows j)) ≤ 0
    simp only [sum_apply,smul_apply,smul_eq_mul]
    exact Finset.sum_nonpos (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (hd i)) (hDir i j hj))

#print axioms actualBookFiniteActive_support_iff_wholeIncidentEdges
#print axioms actualBookFiniteH_completeIntegerIncidence_endpoints
#print axioms actualBookFiniteH_activeCone_eq_integralEdgeReads
end CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
