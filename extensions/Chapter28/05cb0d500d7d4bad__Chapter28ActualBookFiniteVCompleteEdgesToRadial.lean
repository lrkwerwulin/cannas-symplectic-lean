import CannasHarness.Chapter28ActualBookFiniteVOriginalWholeEdge
import CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
import CannasHarness.Chapter28ActualBookSignedRadialBallMark

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesToRadial
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualBookPhysicalRadialDirections
open CannasHarness.Chapter28ActualBookFiniteVOriginalWholeEdge

variable {n : ℕ}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "e" => actualBookIntegralEdgeCovector
local notation "m" => actualBookPrimitiveOutwardVector
local notation "C" => actualBookPhysicalRadialDirections

private theorem inward_edge_nonpos (B : Basis K ℤ Z) (i j : K) :
    e B i (m B j) ≤ 0 := by
  change e B i (actualIntegerVectorCast (actualIntegerOutwardBasis B j))≤0
  rw [actualBookIntegralEdge_outward_pairing]
  by_cases h : i=j <;> simp [h]

/-- From the literal finite-V Q and the entire genuine integral
incident edge list, derive its true positive-step cone. Only the
incidence proposition and its endpoint readout are used from the
earlier finite-H lane. This statement nowhere assumes an output H
presentation or a supplied radial germ. -/
theorem actualBookFiniteV_completeIntegerIncidence_toLiteralSignedRadial (X : Set V)
    (hX : X.Finite) (q : V) (hq : q∈(convexHull ℝ X).extremePoints ℝ)
    (B : Basis K ℤ Z) (len : K → ℝ)
    (hEdges : ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) q B len) :
    ActualBookLiteralSignedRadialCone (convexHull ℝ X) q B := by
  let Q := convexHull ℝ X
  have hqQ : q∈Q := extremePoints_subset hq
  have hConv : Convex ℝ Q := convex_convexHull ℝ X
  intro d
  change d∈C Q q ↔ ∀ i : K, d (m B i)≤0
  constructor
  · intro hd i
    by_contra! hp
    obtain ⟨u,t,_,hNe,hEx,hPos⟩ :=
      exists_actualBookFiniteV_wholeExposedIncidentEdge_positive X hX q hq (m B i) d hd hp
    have hEdge : ActualBookWholeIncidentEdge Q q (segment ℝ q (q+t • u)) :=
      ⟨hEx,⟨q,q+t • u,hNe,rfl⟩,left_mem_segment ℝ q (q+t • u)⟩
    obtain ⟨j,hj⟩ := (hEdges.2 _).mp hEdge
    have hM : q+t • u ∈ segment ℝ q (q+len j • e B j) :=
      hj ▸ right_mem_segment ℝ q (q+t • u)
    rw [segment_eq_image'] at hM
    obtain ⟨r,hr,he⟩ := hM
    change q+r • (q+len j • e B j-q)=q+t • u at he
    rw [add_sub_cancel_left] at he
    rw [←he,add_sub_cancel_left] at hPos
    change 0<r*(len j*e B j (m B i)) at hPos
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.1
      (mul_nonpos_of_nonneg_of_nonpos (hEdges.1 j).le (inward_edge_nonpos B j i)))) hPos
  · intro hr
    have hBasics (i : K) : e B i∈C Q q :=
      ⟨len i,hEdges.1 i,actualBookFiniteH_completeIntegerIncidence_endpoints hEdges i⟩
    have hSingle (i : K) : (-d (m B i)) • e B i∈C Q q :=
      actualBookPhysicalRadial_nonnegative_smul hqQ (hBasics i) (neg_nonneg.mpr (hr i))
    have hSum (s : Finset K) : (∑ i∈s, (-d (m B i)) • e B i)∈C Q q := by
      classical
      induction s using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty]
          exact actualBookPhysicalRadial_zero hqQ
      | insert a s ha hs =>
          rw [Finset.sum_insert ha]
          exact actualBookPhysicalRadial_add hConv hqQ (hSingle a) hs
    exact actualBookSignedEdgeExpansion B d ▸ hSum Finset.univ

#print axioms actualBookFiniteV_completeIntegerIncidence_toLiteralSignedRadial
end CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesToRadial
