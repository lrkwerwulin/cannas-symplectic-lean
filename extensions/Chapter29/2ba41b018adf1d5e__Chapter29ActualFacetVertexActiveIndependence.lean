import CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
import CannasHarness.Chapter28ActualBookVertexInActiveFace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
namespace CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter28ActualBookMinimalActiveFace
open CannasHarness.Chapter28ActualBookVertexInActiveFace

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

/-- The exact global input to the level regularity proof: the full
actual active set of every true extreme vertex has independent
real normal columns, not just a chosen independent subfamily. -/
def FacetVertexActiveIndependent : Prop :=
  ∀ v ∈ P.extremePoints ℝ, LinearIndependent ℝ
    (fun i : facetPhysicalActive A v ↦ realRow (A.rows i.val.val))

/-- The unchanged active labels at an actual point embed into the
unchanged active labels at some true vertex of its actual active face. -/
theorem facetActualActiveEmbedding_to_original_vertex (hP : IsCompact P) (q : V) (hq : q ∈ P) :
    ∃ v ∈ P.extremePoints ℝ, ∃ f : facetPhysicalActive A q ↪ facetPhysicalActive A v,
      ∀ i, (f i).val = i.val := by
  let N := fun i ↦ realRow (A.rows i)
  let H := finiteHalfspacePolytope N A.bounds A.indices
  have hh : P = H := A.carrier
  have hC : IsCompact H := by rw [← hh]; exact hP
  have hqH : q ∈ H := by rw [← hh]; exact hq
  obtain ⟨v,hv,hFace⟩ := actualFiniteActiveFace_has_original_vertex N A.bounds A.indices hC q hqH
  have hvP : v ∈ P.extremePoints ℝ := by rw [hh]; exact hv
  have hT (i : facetPhysicalActive A q) : v (realRow (A.rows i.val.val)) = A.bounds i.val.val :=
    hFace.2 i.val.val i.val.property i.property
  let f : facetPhysicalActive A q ↪ facetPhysicalActive A v :=
    ⟨fun i ↦ ⟨i.val,hT i⟩,fun _ _ hi ↦
      Subtype.ext (congrArg (fun x : facetPhysicalActive A v ↦ x.val) hi)⟩
  exact ⟨v,hvP,f,fun _ ↦ rfl⟩

/-- Independence at actual vertices controls the complete active set
at every point of the same compact finite half-space carrier. -/
theorem facetPhysicalActive_independent_of_vertexIndependent
    (hP : IsCompact P) (hV : FacetVertexActiveIndependent A) (q : V) (hq : q ∈ P) :
    LinearIndependent ℝ (fun i : facetPhysicalActive A q ↦ realRow (A.rows i.val.val)) := by
  obtain ⟨v,hv,f,hf⟩ := facetActualActiveEmbedding_to_original_vertex A hP q hq
  have h := (hV v hv).comp f f.injective
  have hId : (fun i : facetPhysicalActive A v ↦ realRow (A.rows i.val.val)) ∘ f =
      (fun i : facetPhysicalActive A q ↦ realRow (A.rows i.val.val)) := by
    funext i
    change realRow (A.rows (f i).val.val) = realRow (A.rows i.val.val)
    rw [hf i]
  rwa [hId] at h

#print axioms facetActualActiveEmbedding_to_original_vertex
#print axioms facetPhysicalActive_independent_of_vertexIndependent
end CannasHarness.Chapter29ActualFacetVertexActiveIndependence
