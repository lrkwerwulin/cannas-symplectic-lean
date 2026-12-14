import Mathlib.Analysis.Convex.Extreme
import CannasHarness.Chapter28ActualBookVertexTangentFacetMatching
import CannasHarness.Chapter28ActualOriginalBookMarkInputs

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookVertexMarkFromSameGerm
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28ActualBookVertexTangentFacetMatching
open CannasHarness.Chapter28ActualOriginalBookMarkInputs

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "R" => (K → ℝ)

/-- Active integral marking for the original literal presentation,
with the right index set empty at the fully marked vertex. -/
theorem actualBookVertexMark_of_sameQ_germ {bookQ : Set V} (A : ActualPrimitiveFacetPresentation K F bookQ)
    (q : V) (hq : q ∈ bookQ) (B : Basis K ℤ Z) (U : Set V) (hU : IsOpen U) (hqU : q ∈ U)
    (hGerm : ∀ x ∈ U, x ∈ bookQ ↔ ∀ i : K,
      x (realRow (actualIntegerOutwardBasis B i)) ≤ q (realRow (actualIntegerOutwardBasis B i))) :
    ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices q := by
  classical
  obtain ⟨e,he⟩ := actualBookVertex_primitiveActiveLabels A q hq B U hU hqU hGerm
  let idx (i : K) : F := (e i).val
  refine .ofBasis ((actualIntegerOutwardBasis B).reindex (Equiv.sumEmpty K Empty).symm) idx
    (fun i ↦ ((mem_actualBookActiveRows A q (idx i)).mp (e i).property).1) ?_
    (fun i ↦ ((mem_actualBookActiveRows A q (idx i)).mp (e i).property).2) ?_
  · intro i
    rw [Basis.reindex_apply,Equiv.symm_symm,Equiv.sumEmpty_apply_inl]
    exact (he i).1.symm
  · intro f hf hqF
    obtain ⟨i,hi⟩ := e.surjective ⟨f,(mem_actualBookActiveRows A q f).2 ⟨hf,hqF⟩⟩
    exact ⟨i,congrArg Subtype.val hi⟩

/-- The earlier finite-V integer normal germ on coordinate vectors
can be used directly, but only on the actual coordinate image
of the very same book polytope. Exact integer evaluation transports every
inequality and the literal physical center. -/
theorem actualBookVertexMark_of_sameQ_coordinateIntegerGerm {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) (hq : q ∈ bookQ)
    (B : Basis K ℤ Z) (W : Set R) (hW : IsOpen W)
    (hqW : actualBookMomentCoordinates n q ∈ W)
    (hGerm : ∀ z ∈ W, z ∈ (actualBookMomentCoordinates n) '' bookQ ↔ ∀ i : K,
      actualIntegerRealDot (actualIntegerOutwardBasis B i) z ≤
        actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualBookMomentCoordinates n q)) :
    ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices q := by
  let c := actualBookMomentCoordinates n
  have hImage (x : V) : c x ∈ c '' bookQ ↔ x ∈ bookQ := by
    constructor
    · rintro ⟨y,hy,he⟩
      exact c.injective he ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  refine actualBookVertexMark_of_sameQ_germ A q hq B (c ⁻¹' W) (hW.preimage c.continuous) hqW ?_
  intro x hx
  change c x ∈ W at hx
  have h := hGerm (c x) hx
  rw [hImage] at h
  change x ∈ bookQ ↔ ∀ i : K,
    actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualBookMomentCoordinates n x) ≤
      actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualBookMomentCoordinates n q) at h
  simp_rw [actualBookMomentCoordinates_integer_read] at h
  exact h

/-- Exact vertex-only marking input for the previously proved
comparison. This consumes the actual integer germ on the same book polytope
at each true vertex, not any assigned active labels or another carrier. -/
theorem actualBookAllVertexMarks_of_sameQ_integerGerms {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ)
    (hGerms : ∀ q ∈ bookQ.extremePoints ℝ, ∃ (B : Basis K ℤ Z) (W : Set R),
      IsOpen W ∧ actualBookMomentCoordinates n q ∈ W ∧
      ∀ z ∈ W, z ∈ (actualBookMomentCoordinates n) '' bookQ ↔ ∀ i : K,
        actualIntegerRealDot (actualIntegerOutwardBasis B i) z ≤
          actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualBookMomentCoordinates n q)) :
    ∀ q ∈ bookQ.extremePoints ℝ, ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices q := by
  intro q hq
  obtain ⟨B,W,hW,hqW,h⟩ := hGerms q hq
  exact actualBookVertexMark_of_sameQ_coordinateIntegerGerm A q (extremePoints_subset hq) B W hW hqW h

#print axioms actualBookVertexMark_of_sameQ_germ
#print axioms actualBookVertexMark_of_sameQ_coordinateIntegerGerm
#print axioms actualBookAllVertexMarks_of_sameQ_integerGerms
end CannasHarness.Chapter28ActualBookVertexMarkFromSameGerm
