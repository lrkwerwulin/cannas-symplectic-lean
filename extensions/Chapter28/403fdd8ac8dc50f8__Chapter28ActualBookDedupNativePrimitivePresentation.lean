import CannasHarness.Chapter28ActualBookDedupStrictExteriorWitness

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookDedupNativePrimitivePresentation
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels
open CannasHarness.Chapter28ActualBookDedupStrictExteriorWitness

variable {n : ℕ}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "Label" => Z × ℝ
local notation "L" => actualBookFullDedupNormalBounds

/-- The actual native primitive presentation of the identical Q
uses the whole deduplicated label family. No deletion, alternate
carrier, witness assumption, or irredundant-subfamily choice. -/
def actualBookFullDedupPrimitiveFacetPresentation {bookQ : Set V}
    (hV : (bookQ.extremePoints ℝ).Finite) (hQ : IsCompact bookQ) (hNe : bookQ.Nonempty)
    (hConv : Convex ℝ bookQ) (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone bookQ v.val (B v)) :
    ActualPrimitiveFacetPresentation K Label bookQ where
  indices := L hV B
  rows := Prod.fst
  bounds := Prod.snd
  carrier := actualBookFullDedupNormalBounds_carrier hV hQ hNe hConv B hRad
  witness := by
    intro k hk
    obtain ⟨z,hz,hOther⟩ := actualBookFullDedupNormalBounds_strict_irredundant hV hConv B hRad k hk
    exact ⟨z,hz,fun j hj hne ↦ (hOther j hj hne).le⟩
  unitReadout := actualBookFullDedupNormalBounds_unit_readout hV B

/-- The literal original finite-V carrier feeds the actual full
deduplicated primitive presentation. Its local signed radial input
at each actual vertex remains explicit. -/
def actualBookFiniteVFullDedupPrimitiveFacetPresentation (X : Set V)
    (hFin : X.Finite) (hNe : X.Nonempty)
    (B : ↥((convexHull ℝ X).extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone (convexHull ℝ X) v.val (B v)) :
    ActualPrimitiveFacetPresentation K Label (convexHull ℝ X) :=
  actualBookFullDedupPrimitiveFacetPresentation (actualBookFiniteV_trueVertices_finite X hFin)
    (hFin.isCompact_convexHull ℝ) (hNe.mono (subset_convexHull ℝ X)) (convex_convexHull ℝ X) B hRad

/-- Same-carrier handoff to the previously checked native vertex
marks: the exact primitive presentation fed here is constructed,
not another hypothesis. Obtaining the radial hypotheses solely
from the textbook's original complete edges remains separate. -/
theorem actualBookFiniteVFullDedupPresentation_has_nativeVertexMarks (X : Set V)
    (hFin : X.Finite) (hNe : X.Nonempty)
    (B : ↥((convexHull ℝ X).extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone (convexHull ℝ X) v.val (B v)) :
    let A := actualBookFiniteVFullDedupPrimitiveFacetPresentation X hFin hNe B hRad
    ∀ q ∈ (convexHull ℝ X).extremePoints ℝ,
      ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices q := by
  intro A q hq
  let v : ↥((convexHull ℝ X).extremePoints ℝ) := ⟨q,hq⟩
  exact actualBookVertexMark_fromLiteralSignedRadial A (convex_convexHull ℝ X) q
    (extremePoints_subset hq) (B v) (hRad v)

#print axioms actualBookFullDedupPrimitiveFacetPresentation
#print axioms actualBookFiniteVFullDedupPrimitiveFacetPresentation
#print axioms actualBookFiniteVFullDedupPresentation_has_nativeVertexMarks
end CannasHarness.Chapter28ActualBookDedupNativePrimitivePresentation
