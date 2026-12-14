import CannasHarness.Chapter28ActualBookDedupStrictFacetCenter

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookDedupStrictExteriorWitness
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels
open CannasHarness.Chapter28ActualBookDedupWallDirection
open CannasHarness.Chapter28ActualBookDedupStrictFacetCenter

variable {n : ℕ}
local notation "K" => Fin n
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "Label" => Z × ℝ
local notation "m" => actualBookPrimitiveOutwardVector
local notation "e" => actualBookIntegralEdgeCovector
local notation "u" => actualBookDedupWallDirection
local notation "L" => actualBookFullDedupNormalBounds
local notation "atVertex" => actualBookVertexNormalBound

/-- Start on the actual true wall, and step out along the actual
negative inward edge. Even the inequalities at *every* other row
stay strict: finite slack supplies a larger half-step on the other
rows, and the chosen midpoint retains strictness from the wall. -/
theorem actualBookDedupVertexRow_has_literal_strictExteriorStep {bookQ : Set V}
    (hV : (bookQ.extremePoints ℝ).Finite) (hConv : Convex ℝ bookQ)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone bookQ v.val (B v))
    (v : ↥(bookQ.extremePoints ℝ)) (i : K) :
    ∃ t : ℝ, 0 < t ∧ ∃ s : ℝ, 0 < s ∧
      let y := v.val+t • u (B v) i
      let z := y+s • (-(e (B v) i))
      let k := atVertex B v i
      y ∈ bookQ ∧ y (realRow k.1) = k.2 ∧
      (∀ j ∈ L hV B, j ≠ k → y (realRow j.1) < j.2) ∧
      k.2 < z (realRow k.1) ∧
      (∀ j ∈ L hV B, j ≠ k → z (realRow j.1) < j.2) := by
  classical
  obtain ⟨t,ht,hyQ,hyEq,hyStrict⟩ := actualBookDedupVertexRow_has_strictFacetCenter hV hConv B hRad v i
  let y := v.val+t • u (B v) i
  let d := -(e (B v) i)
  let k := atVertex B v i
  let others := (L hV B).erase k
  have hyAlt (j : Label) (hj : j ∈ others) : y (realRow j.1) < j.2 :=
    hyStrict j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  have hyP : y ∈ finiteHalfspacePolytope (realRow ∘ Prod.fst) Prod.snd others :=
    fun j hj ↦ (hyAlt j hj).le
  obtain ⟨r,hr,hR⟩ := nativeFiniteFeasibleDirection (realRow ∘ Prod.fst) Prod.snd others y d hyP
    (fun j hj hJ ↦ False.elim ((hyAlt j hj).ne hJ))
  let s := r/4
  have hs : 0 < s := by dsimp [s]; linarith
  have hHalf : r/2 ∈ Ico (0:ℝ) r := ⟨by linarith,by linarith⟩
  have hFar := hR (r/2) hHalf
  refine ⟨t,ht,s,hs,hyQ,hyEq,hyStrict,?_,?_⟩
  · change k.2 < y (realRow k.1)+s*d (realRow k.1)
    have hd : d (realRow k.1) = 1 := by
      change -(e (B v) i (actualIntegerVectorCast (actualIntegerOutwardBasis (B v) i))) = 1
      rw [actualBookIntegralEdge_outward_pairing,if_pos rfl,neg_neg]
    have hy : y (realRow k.1) = k.2 := hyEq
    rw [hd,hy,mul_one]
    exact lt_add_of_pos_right _ hs
  · intro j hj hne
    have hy := hyAlt j (Finset.mem_erase.mpr ⟨hne,hj⟩)
    have hz := hFar j (Finset.mem_erase.mpr ⟨hne,hj⟩)
    change y (realRow j.1)+(r/2)*d (realRow j.1) ≤ j.2 at hz
    change y (realRow j.1)+s*d (realRow j.1) < j.2
    dsimp [s]
    linarith only [hy,hz]

/-- No row can be dropped from the actual complete deduplicated
family. This is its own strict deletion witness, not a minimal
subfamily chosen among preexisting redundant candidates. -/
theorem actualBookFullDedupNormalBounds_strict_irredundant {bookQ : Set V}
    (hV : (bookQ.extremePoints ℝ).Finite) (hConv : Convex ℝ bookQ)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone bookQ v.val (B v))
    (k : Label) (hk : k ∈ L hV B) :
    ∃ z : V, k.2 < z (realRow k.1) ∧
      ∀ j ∈ L hV B, j ≠ k → z (realRow j.1) < j.2 := by
  obtain ⟨v,i,rfl⟩ := (mem_actualBookFullDedupNormalBounds hV B k).mp hk
  obtain ⟨t,_,s,_,_,_,_,hBad,hGood⟩ :=
    actualBookDedupVertexRow_has_literal_strictExteriorStep hV hConv B hRad v i
  exact ⟨(v.val+t • u (B v) i)+s • (-(e (B v) i)),hBad,hGood⟩

theorem actualBookFullDedupNormalBounds_deletion_strictly_enlarges {bookQ : Set V}
    (hV : (bookQ.extremePoints ℝ).Finite) (hConv : Convex ℝ bookQ)
    (B : ↥(bookQ.extremePoints ℝ) → Basis K ℤ Z)
    (hRad : ∀ v, ActualBookLiteralSignedRadialCone bookQ v.val (B v))
    (k : Label) (hk : k ∈ L hV B) :
    bookQ ⊂ {x : V | ∀ j ∈ L hV B, j ≠ k → x (realRow j.1) ≤ j.2} := by
  have hSub : bookQ ⊆ {x : V | ∀ j ∈ L hV B, j ≠ k → x (realRow j.1) ≤ j.2} :=
    fun x hx j hj _ ↦ actualBookFullDedupNormalBounds_supports hV B hRad hj x hx
  obtain ⟨z,hOutside,hOthers⟩ :=
    actualBookFullDedupNormalBounds_strict_irredundant hV hConv B hRad k hk
  exact (Set.ssubset_iff_of_subset hSub).mpr
    ⟨z,fun j hj hne ↦ (hOthers j hj hne).le,
      fun hz ↦ (not_lt_of_ge (actualBookFullDedupNormalBounds_supports hV B hRad hk z hz)) hOutside⟩

#print axioms actualBookDedupVertexRow_has_literal_strictExteriorStep
#print axioms actualBookFullDedupNormalBounds_strict_irredundant
#print axioms actualBookFullDedupNormalBounds_deletion_strictly_enlarges
end CannasHarness.Chapter28ActualBookDedupStrictExteriorWitness
