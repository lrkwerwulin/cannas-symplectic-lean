import CannasHarness.Chapter28StrictSelectedFacet

/-! The actual simultaneous active face through any point contains an
actual extreme point of the original compact carrier. No active-face
vertex or connectedness witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28ActiveFaceVertex
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28StrictSelectedFacet
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
  (S : ActualIrredundantHalfspaceSelection L c P) (q : V)

/-- The whole original carrier cut out by every selected constraint
active at q, including the genuine empty-active case F=P. -/
def actualSimultaneousActiveFace : Set V :=
  {x∈P | ∀i∈S.indices,L i q=c i→L i x=c i}

theorem actualSimultaneousActiveFace_contains (hq : q∈P) :
    q∈actualSimultaneousActiveFace L c P S q :=
  ⟨hq,fun _ _ h ↦ h⟩

theorem actualSimultaneousActiveFace_extreme :
    IsExtreme ℝ P (actualSimultaneousActiveFace L c P S q) := by
  refine ⟨fun _ hx ↦ hx.1,?_⟩
  intro x hx y hy z hz hseg
  refine ⟨hx,?_⟩
  intro i hi hqi
  have he := (actual_selected_facet_exposed L c P S i hi).isExtreme
  have hxF := he.left_mem_of_mem_openSegment hx hy ⟨hz.1,hz.2 i hi hqi⟩ hseg
  exact hxF.2

theorem actualSimultaneousActiveFace_compact (hP : IsCompact P) :
    IsCompact (actualSimultaneousActiveFace L c P S q) := by
  have hEq : actualSimultaneousActiveFace L c P S q=
      P∩⋂i∈S.indices,⋂(_ : L i q=c i),{x | L i x=c i} := by
    ext x
    simp [actualSimultaneousActiveFace]
  rw [hEq]
  apply hP.inter_right
  exact isClosed_iInter (fun i ↦ isClosed_iInter (fun _ ↦ isClosed_iInter (fun _ ↦
    isClosed_eq (L i).continuous continuous_const)))

/-- Compactness produces a genuine vertex of the original P in the
same simultaneous active face. No finiteness/vertex-list or convexity
witness is supplied; the exposed-face inclusion handles transfer. -/
theorem actual_active_supports_extend_to_original_vertex (hP : IsCompact P) (hq : q∈P) :
    ∃p∈P.extremePoints ℝ,∀i∈S.indices,L i q=c i→L i p=c i := by
  have hF := actualSimultaneousActiveFace_compact L c P S q hP
  have hn := actualSimultaneousActiveFace_contains L c P S q hq
  obtain ⟨p,hp⟩ := hF.extremePoints_nonempty ⟨q,hn⟩
  exact ⟨p,(actualSimultaneousActiveFace_extreme L c P S q).extremePoints_subset_extremePoints hp,hp.1.2⟩

end CannasHarness.Chapter28ActiveFaceVertex
