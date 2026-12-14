import CannasHarness.Chapter28ActualBookVertexInActiveFace
import CannasHarness.Chapter28ActualOriginalBookMarkInputs

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
noncomputable section
open Set Module
namespace CannasHarness.Chapter28ActualBookAllFaceMarksFromVertices
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualBookMinimalActiveFace
open CannasHarness.Chapter28ActualBookVertexInActiveFace
open CannasHarness.Chapter28ActualOriginalBookMarkInputs

variable {N F : Type} [Fintype N]
local notation "V" => ((N → ℝ) →L[ℝ] ℝ)
variable (normal : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
local notation "n" => (fun f ↦ realIntegerLatticePoint (normal f))
local notation "P" => finiteHalfspacePolytope n bound rows
local notation "Mark" => ActualBookActiveIntegralMarkAt normal bound rows

omit [Fintype N] in
/-- Integral inheritance along a literal inclusion of active rows:
the same ambient integral basis is reindexed, moving formerly
active columns to the inactive side, without changing any column. -/
theorem actualBookMark_of_active_subset {q v : V} (hv : Mark v)
    (hsub : ∀ f ∈ rows, q (n f) = bound f → v (n f) = bound f) :
    Mark q := by
  classical
  rcases hv with @⟨I,J,hI,hJ,hDec,B,idx,hIdx,hRow,_hActive,hCover⟩
  let U : Set I := {i | q (n (idx i)) = bound (idx i)}
  let e : U ⊕ ((Uᶜ : Set I) ⊕ J) ≃ I ⊕ J :=
    (Equiv.sumAssoc U (Uᶜ : Set I) J).symm.trans
      ((Equiv.Set.sumCompl U).sumCongr (Equiv.refl J))
  let idx' (i : U) := idx i
  refine .ofBasis (B.reindex e.symm) idx' (fun i ↦ hIdx i) ?_ (fun i ↦ i.property) ?_
  · intro i
    rw [Basis.reindex_apply,Equiv.symm_symm]
    change B (Sum.inl i.val) = normal (idx i)
    exact hRow i
  · intro f hf hq
    obtain ⟨i,hi⟩ := hCover f hf (hsub f hf hq)
    let j : U := ⟨i,by change q (n (idx i)) = bound (idx i); rw [hi]; exact hq⟩
    exact ⟨j,hi⟩

/-- Every attained value inherits a full integral book marking
from a genuine vertex of its own smallest active face. Only
book markings at literal extreme vertices are inputs. -/
theorem actualBookMark_at_of_vertexMarks (hP : IsCompact P)
    (hVertices : ∀ v ∈ Set.extremePoints ℝ P, Mark v) (q : V) (hq : q ∈ P) :
    Mark q := by
  obtain ⟨v,hv,hvFace⟩ := actualFiniteActiveFace_has_original_vertex n bound rows hP q hq
  exact actualBookMark_of_active_subset normal bound rows (hVertices v hv) hvFace.2

theorem actualBookMark_all_iff_vertices (hP : IsCompact P) :
    (∀ q ∈ P, Mark q) ↔ ∀ v ∈ Set.extremePoints ℝ P, Mark v :=
  ⟨fun h v hv ↦ h v (extremePoints_subset hv),
    fun h q hq ↦ actualBookMark_at_of_vertexMarks normal bound rows hP h q hq⟩

#print axioms actualBookMark_of_active_subset
#print axioms actualBookMark_at_of_vertexMarks
#print axioms actualBookMark_all_iff_vertices
end CannasHarness.Chapter28ActualBookAllFaceMarksFromVertices
