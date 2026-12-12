import CannasHarness.Chapter28AnyActiveBasisExtension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Module
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28VertexActiveSupportBasis
open CannasHarness.Chapter28ActiveFaceVertex
open CannasHarness.Chapter28AnyActiveBasisExtension
namespace CannasHarness.ActiveBasisRawAudit.Face
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
  (S : ActualIrredundantHalfspaceSelection L c P) (q : V)
example (hq : q∈P) : q∈actualSimultaneousActiveFace L c P S q :=
  actualSimultaneousActiveFace_contains L c P S q hq
example : IsExtreme ℝ P (actualSimultaneousActiveFace L c P S q) :=
  actualSimultaneousActiveFace_extreme L c P S q
example (hP : IsCompact P) : IsCompact (actualSimultaneousActiveFace L c P S q) :=
  actualSimultaneousActiveFace_compact L c P S q hP
example (hP : IsCompact P) (hq : q∈P) :
    ∃p∈P.extremePoints ℝ,∀i∈S.indices,L i q=c i→L i p=c i :=
  actual_active_supports_extend_to_original_vertex L c P S q hP hq
example (hStrict : ∀i∈S.indices,L i q<c i) : actualSimultaneousActiveFace L c P S q=P := by
  ext x
  constructor
  · exact fun h ↦ h.1
  · intro hx
    refine ⟨hx,?_⟩
    intro i hi he
    exact False.elim ((ne_of_lt (hStrict i hi)) he)
example (hEmpty : S.indices=∅) : actualSimultaneousActiveFace L c P S q=P := by
  ext x
  simp [actualSimultaneousActiveFace,hEmpty]
end CannasHarness.ActiveBasisRawAudit.Face

namespace CannasHarness.ActiveBasisRawAudit.Vertex
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [Fintype J] [DecidableEq J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (c : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P)
  (B : Basis J ℤ Gamma) (C : (D→L[ℝ]ℝ)≃L[ℝ](J→ℝ))
  (hC : ∀j x,x (B j).val=C x j) (p : D→L[ℝ]ℝ) (U : Set (D→L[ℝ]ℝ))
  (hU : IsOpen U) (hp : p∈U) (hG : ∀x∈U,x∈P ↔ ∀j,C (x-p) j≤0)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
include hC hU hp hG hPrim
example (j : J) : p (normal (actualSelectedIntegralBasisIndex Gamma normal c P S B C hC p U hU hp hG hPrim j).val).val=
    c (actualSelectedIntegralBasisIndex Gamma normal c P S B C hC p U hU hp hG hPrim j).val :=
  actualSelectedIntegralBasisIndex_active Gamma normal c P S B C hC p U hU hp hG hPrim j
example (i : I) (hi : i∈S.indices) (ha : p (normal i).val=c i) :
    ∃j : J,(actualSelectedIntegralBasisIndex Gamma normal c P S B C hC p U hU hp hG hPrim j).val=i :=
  actual_vertex_active_support_exhaustion Gamma normal c P S B C hC p U hU hp hG hPrim i hi ha
example (i : I) : i∈actualActiveSupportIndices Gamma normal c S.indices p ↔
    ∃j : J,(actualSelectedIntegralBasisIndex Gamma normal c P S B C hC p U hU hp hG hPrim j).val=i :=
  actual_vertex_active_support_iff Gamma normal c P S B C hC p U hU hp hG hPrim i
end CannasHarness.ActiveBasisRawAudit.Vertex

namespace CannasHarness.ActiveBasisRawAudit.Arbitrary
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [Fintype J] [DecidableEq J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (c : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := J) Gamma P p))
include hCompact hq hPrim hCharts
example : Nonempty (ActualActiveNormalsBasisExtension (J := J) Gamma normal c P S.indices q) :=
  exists_actual_active_normals_basis_extension Gamma normal c P S hCompact q hq hPrim hCharts
example : (actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts).vertex∈P.extremePoints ℝ :=
  (actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts).vertex_extreme
example (i : I) (hi : i∈S.indices) (ha : q (normal i).val=c i) :
    (actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts).vertex (normal i).val=c i :=
  (actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts).active_at_vertex i hi ha
example : Function.Injective (actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts).indexEmbedding :=
  (actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts).indexEmbedding.injective
example (i : actualActiveSupportIndices Gamma normal c S.indices q) :
    normal i.val=(actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts).basis
      ((actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts).indexEmbedding i) :=
  (actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts).normal_value i
example : LinearIndependent ℤ (fun i : actualActiveSupportIndices Gamma normal c S.indices q ↦ normal i.val) :=
  actual_active_normal_family_linearlyIndependent Gamma normal c P S.indices q
    (actualActiveNormalsBasisExtension Gamma normal c P S hCompact q hq hPrim hCharts)
end CannasHarness.ActiveBasisRawAudit.Arbitrary

namespace CannasHarness.ActiveBasisRawAudit.RawFiniteH
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [Fintype I] [Fintype J] [DecidableEq J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (c : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := J) Gamma P p))
  (hP : P={x | ∀i,x (normal i).val≤c i})
  (hPrim : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
include hCompact hq hCharts hPrim in
example : Nonempty (ActualActiveNormalsBasisExtension (J := J) Gamma normal c P
    (actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P hP).indices q) :=
  exists_raw_finite_halfspace_active_basis_extension Gamma normal c P hCompact q hq hCharts hP hPrim
end CannasHarness.ActiveBasisRawAudit.RawFiniteH
#print axioms CannasHarness.Chapter28ActiveFaceVertex.actualSimultaneousActiveFace
#print axioms CannasHarness.Chapter28ActiveFaceVertex.actualSimultaneousActiveFace_contains
#print axioms CannasHarness.Chapter28ActiveFaceVertex.actualSimultaneousActiveFace_extreme
#print axioms CannasHarness.Chapter28ActiveFaceVertex.actualSimultaneousActiveFace_compact
#print axioms CannasHarness.Chapter28ActiveFaceVertex.actual_active_supports_extend_to_original_vertex
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualOriginalIntegralOrthantGerm
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualOriginalIntegralOrthantGerm.mk
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualOriginalIntegralOrthantGerm.basis
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualOriginalIntegralOrthantGerm.coordinates
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualOriginalIntegralOrthantGerm.pairing
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualOriginalIntegralOrthantGerm.neighborhood
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualOriginalIntegralOrthantGerm.open_neighborhood
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualOriginalIntegralOrthantGerm.vertex_mem
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualOriginalIntegralOrthantGerm.carrier_germ
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualActiveNormalsBasisExtension
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualActiveNormalsBasisExtension.mk
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualActiveNormalsBasisExtension.vertex
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualActiveNormalsBasisExtension.vertex_extreme
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualActiveNormalsBasisExtension.basis
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualActiveNormalsBasisExtension.active_at_vertex
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualActiveNormalsBasisExtension.indexEmbedding
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.ActualActiveNormalsBasisExtension.normal_value
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.exists_actual_active_normals_basis_extension
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.actualActiveNormalsBasisExtension
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.actual_active_normal_family_linearlyIndependent
#print axioms CannasHarness.Chapter28AnyActiveBasisExtension.exists_raw_finite_halfspace_active_basis_extension
#print axioms CannasHarness.Chapter28VertexActiveSupportBasis.actual_selected_coordinate_support_active
#print axioms CannasHarness.Chapter28VertexActiveSupportBasis.actualActiveSupportIndices
#print axioms CannasHarness.Chapter28VertexActiveSupportBasis.mem_actualActiveSupportIndices
#print axioms CannasHarness.Chapter28VertexActiveSupportBasis.actualSelectedIntegralBasisIndex_active
#print axioms CannasHarness.Chapter28VertexActiveSupportBasis.actual_vertex_active_support_exhaustion
#print axioms CannasHarness.Chapter28VertexActiveSupportBasis.actual_vertex_active_support_iff
