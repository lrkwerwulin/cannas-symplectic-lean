import CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
import CannasHarness.Chapter28ActualBookSignedRadialBallMark

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookFiniteHIncidentMarksToGerm
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualBookFiniteActiveRadial
open CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookExplicitVertexRadius

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)

/-- A complete list of actual incident edges determines the true
one-sided radial cone of the literal compact original finite H Q. -/
theorem actualBookFiniteH_completeIntegerIncidence_toSignedRadial {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (hQ : IsCompact bookQ)
    (q : V) (hq : q ∈ bookQ.extremePoints ℝ)
    (B : Basis K ℤ Z) (len : K → ℝ)
    (hEdges : ActualBookFiniteHCompleteIntegerIncidence bookQ q B len) :
    ActualBookLiteralSignedRadialCone bookQ q B := by
  intro d
  exact (actualBookActiveRadial_iff_positiveStep A q (extremePoints_subset hq) d).symm.trans
    (actualBookFiniteH_activeCone_eq_integralEdgeReads A hQ q hq B len hEdges d)

/-- The ball uses the very lengths in the complete original list,
not new short pieces selected by an arbitrary radial witness. -/
theorem actualBookFiniteH_completeIntegerIncidence_toExactVertexBall {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (hQ : IsCompact bookQ)
    (q : V) (hq : q ∈ bookQ.extremePoints ℝ) (B : Basis K ℤ Z) (len : K → ℝ)
    (hEdges : ActualBookFiniteHCompleteIntegerIncidence bookQ q B len) :
    0 < actualBookVertexBallRadius B len ∧
      ∀ x ∈ Metric.ball q (actualBookVertexBallRadius B len),
        x ∈ bookQ ↔ ∀ i : K,
          x (actualBookPrimitiveOutwardVector B i) ≤ q (actualBookPrimitiveOutwardVector B i) := by
  have hqQ : q ∈ bookQ := extremePoints_subset hq
  have hConv := actualBookFiniteH_isConvex A
  have hCone := actualBookFiniteH_completeIntegerIncidence_toSignedRadial A hQ q hq B len hEdges
  refine actualBookVertexBall_of_edges_and_support hConv B len hEdges.1 q hqQ
    (actualBookFiniteH_completeIntegerIncidence_endpoints hEdges) ?_
  intro x hx i
  have hs : q + (1 : ℝ) • (x-q) ∈ bookQ := by simpa only [one_smul,add_sub_cancel] using hx
  exact sub_nonpos.mp ((hCone (x-q)).mp ⟨1,one_pos,hs⟩ i)

/-- Feeds the exact existing same-Q marked interface at every true
vertex. It still requires actual primitive H and complete integral
incidence supplied on that same compact Q, not its abstract faces. -/
theorem actualBookFiniteH_allVertexMarks_of_completeIntegerIncidence {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (hQ : IsCompact bookQ)
    (hEdges : ∀ q ∈ bookQ.extremePoints ℝ, ∃ (B : Basis K ℤ Z) (len : K → ℝ),
      ActualBookFiniteHCompleteIntegerIncidence bookQ q B len) :
    ∀ q ∈ bookQ.extremePoints ℝ,
      ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices q := by
  intro q hq
  obtain ⟨B,len,hFull⟩ := hEdges q hq
  obtain ⟨hr,hBall⟩ := actualBookFiniteH_completeIntegerIncidence_toExactVertexBall A hQ q hq B len hFull
  exact CannasHarness.Chapter28ActualBookVertexMarkFromSameGerm.actualBookVertexMark_of_sameQ_germ A q
    (extremePoints_subset hq) B (Metric.ball q (actualBookVertexBallRadius B len))
    Metric.isOpen_ball (Metric.mem_ball_self hr) hBall

#print axioms actualBookFiniteH_completeIntegerIncidence_toSignedRadial
#print axioms actualBookFiniteH_completeIntegerIncidence_toExactVertexBall
#print axioms actualBookFiniteH_allVertexMarks_of_completeIntegerIncidence
end CannasHarness.Chapter28ActualBookFiniteHIncidentMarksToGerm
