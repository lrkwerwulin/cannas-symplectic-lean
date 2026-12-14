import CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesToRadial
import CannasHarness.Chapter28ActualBookDedupNativePrimitivePresentation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesNativePresentation
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookDedupNativePrimitivePresentation
open CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesToRadial

variable {n : ℕ}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "Label" => Z × ℝ

/-- The actual complete-edge input at every true finite-V vertex
feeds a native irredundant primitive presentation on the same Q.
Neither the output H data nor even a signed radial germ is supplied. -/
def actualBookFiniteV_completeEdges_nativePrimitivePresentation (X : Set V)
    (hFin : X.Finite) (hNe : X.Nonempty)
    (B : ↥((convexHull ℝ X).extremePoints ℝ) → Basis K ℤ Z)
    (len : ↥((convexHull ℝ X).extremePoints ℝ) → K → ℝ)
    (hEdges : ∀ v, ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) v.val (B v) (len v)) :
    ActualPrimitiveFacetPresentation K Label (convexHull ℝ X) :=
  actualBookFiniteVFullDedupPrimitiveFacetPresentation X hFin hNe B (fun v ↦
    actualBookFiniteV_completeIntegerIncidence_toLiteralSignedRadial X hFin v.val v.property
      (B v) (len v) (hEdges v))

theorem actualBookFiniteV_completeEdges_has_nativeVertexMarks (X : Set V)
    (hFin : X.Finite) (hNe : X.Nonempty)
    (B : ↥((convexHull ℝ X).extremePoints ℝ) → Basis K ℤ Z)
    (len : ↥((convexHull ℝ X).extremePoints ℝ) → K → ℝ)
    (hEdges : ∀ v, ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) v.val (B v) (len v)) :
    let A := actualBookFiniteV_completeEdges_nativePrimitivePresentation X hFin hNe B len hEdges
    ∀ q∈(convexHull ℝ X).extremePoints ℝ,
      ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices q :=
  actualBookFiniteVFullDedupPresentation_has_nativeVertexMarks X hFin hNe B (fun v ↦
    actualBookFiniteV_completeIntegerIncidence_toLiteralSignedRadial X hFin v.val v.property
      (B v) (len v) (hEdges v))

#print axioms actualBookFiniteV_completeEdges_nativePrimitivePresentation
#print axioms actualBookFiniteV_completeEdges_has_nativeVertexMarks
end CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesNativePresentation
