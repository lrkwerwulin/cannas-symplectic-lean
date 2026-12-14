import CannasHarness.Chapter28ActualBookNearestMarkedRow
import Mathlib.Analysis.Convex.Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11800000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookNearestMarkedRow

variable {n : ℕ}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "Label" => Z × ℝ
local notation "m" => actualBookPrimitiveOutwardVector

/-- The pair retains the actual primitive integral direction and
its true bound in the same physical Q. -/
def actualBookVertexNormalBound {bookQ : Set V}
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (v : ↥(bookQ.extremePoints ℝ)) (i : K) : Label :=
  (actualIntegerOutwardBasis (B v) i, v.val (m (B v) i))

/-- Enumerate the full primitive normal-and-bound pairs, merging
exactly equal labels, not making an arbitrary sublist selection. -/
def actualBookFullDedupNormalBounds {bookQ : Set V} (hV : (bookQ.extremePoints ℝ).Finite)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z) : Finset Label := by
  classical
  letI : Fintype ↥(bookQ.extremePoints ℝ) := hV.fintype
  exact Finset.univ.image (fun vi : ↥(bookQ.extremePoints ℝ) × K ↦ actualBookVertexNormalBound B vi.1 vi.2)

theorem mem_actualBookFullDedupNormalBounds {bookQ : Set V} (hV : (bookQ.extremePoints ℝ).Finite)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z) (ℓ : Label) :
    ℓ ∈ actualBookFullDedupNormalBounds hV B ↔
      ∃ (v : ↥(bookQ.extremePoints ℝ)) (i : K), actualBookVertexNormalBound B v i = ℓ := by
  classical
  simp [actualBookFullDedupNormalBounds,Prod.exists]

theorem actualBookFullDedupNormalBounds_unit_readout {bookQ : Set V}
    (hV : (bookQ.extremePoints ℝ).Finite) (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (ℓ : Label) (hℓ : ℓ ∈ actualBookFullDedupNormalBounds hV B) :
    HasUnitReadout ℓ.1 := by
  obtain ⟨v,i,rfl⟩ := (mem_actualBookFullDedupNormalBounds hV B ℓ).mp hℓ
  refine ⟨-(B v i),?_⟩
  change (∑ j : K, actualIntegerOutwardBasis (B v) i j * (-(B v i)) j) = 1
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,actualIntegerOutwardBasis_pairing,ite_true,neg_neg]

/-- Exact finite halfspace carrier, when the actual original vertex
set is finite and the physical signed radial data are given. No
irredundance assertion is made merely from the deduplication. -/
theorem actualBookFullDedupNormalBounds_carrier {bookQ : Set V}
    (hV : (bookQ.extremePoints ℝ).Finite) (hQ : IsCompact bookQ)
    (hNe : bookQ.Nonempty) (hConv : Convex ℝ bookQ)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone bookQ v.val (B v)) :
    bookQ = finiteHalfspacePolytope (realRow ∘ Prod.fst) Prod.snd (actualBookFullDedupNormalBounds hV B) := by
  have hReads (x : V) := actualBookCompactConvex_mem_iff_originalVertexRows hQ hNe hConv B hRad x
  ext x
  change x ∈ bookQ ↔ ∀ ℓ ∈ actualBookFullDedupNormalBounds hV B, x (realRow ℓ.1) ≤ ℓ.2
  rw [hReads x]
  constructor
  · intro h ℓ hℓ
    obtain ⟨v,i,rfl⟩ := (mem_actualBookFullDedupNormalBounds hV B ℓ).mp hℓ
    exact h v i
  · intro h v i
    exact h (actualBookVertexNormalBound B v i)
      ((mem_actualBookFullDedupNormalBounds hV B _).mpr ⟨v,i,rfl⟩)

theorem actualBookFiniteV_trueVertices_finite (X : Set V) (hFin : X.Finite) :
    ((convexHull ℝ X).extremePoints ℝ).Finite :=
  hFin.subset extremePoints_convexHull_subset

/-- Literal finite V corollary: compactness, convexity and finite
vertex set come from X. The input still supplies a real original
signed radial germ at every true vertex, not only an edge list. -/
theorem actualBookFiniteVFullDedupNormalBounds_carrier (X : Set V)
    (hFin : X.Finite) (hNe : X.Nonempty)
    (B : ↥((convexHull ℝ X).extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone (convexHull ℝ X) v.val (B v)) :
    convexHull ℝ X = finiteHalfspacePolytope (realRow ∘ Prod.fst) Prod.snd
      (actualBookFullDedupNormalBounds (actualBookFiniteV_trueVertices_finite X hFin) B) :=
  actualBookFullDedupNormalBounds_carrier (actualBookFiniteV_trueVertices_finite X hFin)
    (hFin.isCompact_convexHull ℝ) (hNe.mono (subset_convexHull ℝ X)) (convex_convexHull ℝ X) B hRad

#print axioms mem_actualBookFullDedupNormalBounds
#print axioms actualBookFullDedupNormalBounds_unit_readout
#print axioms actualBookFullDedupNormalBounds_carrier
#print axioms actualBookFiniteVFullDedupNormalBounds_carrier
end CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels
