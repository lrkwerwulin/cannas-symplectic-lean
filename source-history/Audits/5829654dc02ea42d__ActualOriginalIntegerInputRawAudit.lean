import CannasHarness.Chapter28OriginalInputSelectedFacets
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Module Topology
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28IntegerEdgesActualNormalGerms
open CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
open CannasHarness.Chapter28StandardLatticeCovectorTransport
open CannasHarness.Chapter28OriginalIntegerConstructionInput
open CannasHarness.Chapter28OriginalInputSelectedFacets
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28VertexActiveSupportBasis
open CannasHarness.Chapter28AnyActiveBasisExtension
namespace ActualOriginalIntegerInputRawAudit
section Lattice
variable {n : ℕ}
example : IntegerEdgeVector n≃ₗ[ℤ](actualStandardPeriodLattice (n:=n)) := actualStandardPeriodLatticeEquiv
example (z : IntegerEdgeVector n) : (actualStandardPeriodLatticeEquiv z).val=actualIntegerVectorCast z :=
  actualStandardPeriodLatticeEquiv_value z
example (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) : Basis (Fin n) ℤ (actualStandardPeriodLattice (n:=n)) :=
  actualStandardLatticeBasis B
example (i : Fin n) : (actualStandardLatticeBasis (Pi.basisFun ℤ (Fin n)) i).val=(Pi.basisFun ℝ (Fin n)) i :=
  actualStandardPeriodBasis_compatible i
example : RealEdgeVector n≃L[ℝ](RealEdgeVector n→L[ℝ]ℝ) := actualStandardCovectorDot
example (x y : RealEdgeVector n) : actualStandardCovectorDot x y=∑i : Fin n,x i*y i :=
  actualStandardCovectorDot_value x y
example (x : RealEdgeVector n) (z : IntegerEdgeVector n) : actualStandardCovectorDot x (actualIntegerVectorCast z)=
    actualIntegerRealDot z x := actualStandardCovectorDot_integer x z
example (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) (i : Fin n) (f : RealEdgeVector n→L[ℝ]ℝ) :
    f (actualStandardLatticeBasis (actualIntegerOutwardBasis B) i).val=
      actualOriginalIntegerNormalCoordinates B f i := actualOriginalIntegerNormalCoordinates_pairing B i f
end Lattice
section Original
variable {n : ℕ} (vertices : Set (RealEdgeVector n)) (hV : vertices.Finite)
  (B : (p : ActualFiniteVVertex vertices)→Basis (Fin n) ℤ (IntegerEdgeVector n))
  (length : ActualFiniteVVertex vertices→Fin n→ℝ) (hLength : ∀p i,0<length p i)
  (hEdges : ∀p : ActualFiniteVVertex vertices,
    HasActualCompleteIntegerEdgeBasis vertices p.val (B p) (length p))
  (hP : (convexHull ℝ vertices).Nonempty)
include hV hLength hEdges hP
local notation "Gamma" => actualStandardPeriodLattice (n:=n)
local notation "NN" => actualOriginalIntegerLatticeNormal vertices B
local notation "cc" => actualOriginalIntegerLatticeBound vertices B
local notation "PP" => actualOriginalIntegerCovectorCarrier vertices
local notation "SS" => actualOriginalInputFacetSelection vertices hV B length hLength hEdges hP
local notation "II" => ActualFiniteVNormalIndex vertices n
-- Only original finiteV/full integer edges above;NONE of the original
-- construction's hCharts/H/primitive/selection inputs are assumed.
example (x : RealEdgeVector n) : actualStandardCovectorDot x∈PP↔x∈convexHull ℝ vertices :=
  actualOriginalIntegerCovectorCarrier_mem vertices x
example : IsCompact PP := actualOriginalIntegerCovectorCarrier_compact vertices hV
example (j : II) (k : ℤ) (v : Gamma) (he : NN j=k•v) : IsUnit k :=
  actualOriginalIntegerLatticeNormal_primitive vertices B j k v he
example : PP={f : RealEdgeVector n→L[ℝ]ℝ | ∀j : II,f (NN j).val≤cc j} :=
  actualOriginalIntegerCovectorCarrier_halfspaces vertices hV B length hLength hEdges hP
example (p : ActualFiniteVVertex vertices) : Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n)
    Gamma PP (actualStandardCovectorDot p.val)) :=
  exists_actual_original_integer_vertex_germ vertices hV B length hLength hEdges p
example : ∀f∈(PP).extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma PP f) :=
  actualOriginalIntegerCovectorCarrier_hCharts vertices hV B length hLength hEdges
example : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma NN) cc PP := SS
example : PP=selectedHalfspaceCarrier (actualOriginalNormalEvaluation Gamma NN) cc (SS).indices :=
  actualOriginalInputFacetSelection_carrier vertices hV B length hLength hEdges hP
example (i : II) (hi : i∈(SS).indices) : ∃f : RealEdgeVector n→L[ℝ]ℝ,
    (∀j∈(SS).indices,j≠i→f (NN j).val≤cc j)∧cc i<f (NN i).val :=
  actualOriginalInputFacetSelection_violation vertices hV B length hLength hEdges hP i hi
example : Function.Injective (fun i : (SS).indices↦(NN i.val,cc i.val)) :=
  actualOriginalInput_selected_normal_bound_injective vertices hV B length hLength hEdges hP
example (p : RealEdgeVector n→L[ℝ]ℝ) (hp : p∈(PP).extremePoints ℝ) :
    ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma PP p :=
  actualOriginalInputVertexGerm vertices hV B length hLength hEdges p hp
example (p : RealEdgeVector n→L[ℝ]ℝ) (hp : p∈(PP).extremePoints ℝ) :
    Fin n≃{i : II // i∈actualActiveSupportIndices Gamma NN cc (SS).indices p} :=
  actualOriginalInputSelectedActiveEquiv vertices hV B length hLength hEdges hP p hp
example (p : RealEdgeVector n→L[ℝ]ℝ) (hp : p∈(PP).extremePoints ℝ) (j : Fin n) :
    NN (actualOriginalInputSelectedActiveEquiv vertices hV B length hLength hEdges hP p hp j).val=
      (actualOriginalInputVertexGerm vertices hV B length hLength hEdges p hp).basis j :=
  actualOriginalInputSelectedActiveEquiv_normal vertices hV B length hLength hEdges hP p hp j
example (p : RealEdgeVector n→L[ℝ]ℝ) (hp : p∈(PP).extremePoints ℝ) :
    Nat.card {i : II // i∈actualActiveSupportIndices Gamma NN cc (SS).indices p}=n :=
  actualOriginalInput_selected_active_card vertices hV B length hLength hEdges hP p hp
-- Calibration:pairwise equal selected rows cannot be falsely counted twice.
theorem duplicate_selected_pair_is_same (i j : (SS).indices) (h : (NN i.val,cc i.val)=(NN j.val,cc j.val)) : i=j :=
  actualOriginalInput_selected_normal_bound_injective vertices hV B length hLength hEdges hP h
end Original
-- Genuine zero-dimensional standard period lattice is allowed.
example (x : actualStandardPeriodLattice (n:=0)) : x=0 := Subsingleton.elim _ _
end ActualOriginalIntegerInputRawAudit

#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInputFacetSelection
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInputFacetSelection_carrier
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInputFacetSelection_violation
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInput_selected_normal_bound_injective
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInputVertexGerm
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInput_selected_primitive
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInputLocalBasisIndex
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInput_selected_active_iff
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInputLocalBasisIndex_normal
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInputSelectedActiveEquiv
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInputSelectedActiveEquiv_normal
#print axioms CannasHarness.Chapter28OriginalInputSelectedFacets.actualOriginalInput_selected_active_card
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.actualOriginalIntegerCovectorCarrier
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.actualOriginalIntegerCovectorCarrier_mem
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.actualOriginalIntegerCovectorCarrier_compact
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.actualOriginalIntegerLatticeNormal
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.actualOriginalIntegerLatticeBound
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.actualOriginalIntegerLatticeNormal_evaluation
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.actualOriginalIntegerLatticeNormal_primitive
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.actualOriginalIntegerCovectorCarrier_halfspaces
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.exists_actual_original_integer_vertex_germ
#print axioms CannasHarness.Chapter28OriginalIntegerConstructionInput.actualOriginalIntegerCovectorCarrier_hCharts
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardIntegerCastHom
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardIntegerCast_injective
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardPeriodLattice
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardPeriodLatticeEquiv
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardPeriodLatticeEquiv_value
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardLatticeBasis
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardLatticeBasis_value
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualBasisCovectorCoordinates
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualBasisCovectorCoordinates_value
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardCovectorDot
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardCovectorDot_basis
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardCovectorDot_value
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardCovectorDot_integer
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualOriginalIntegerNormalCoordinates
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualOriginalIntegerNormalCoordinates_pairing
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualStandardPeriodBasis_compatible
#print axioms CannasHarness.Chapter28StandardLatticeCovectorTransport.actualOriginalIntegerNormalCoordinates_dot
#print axioms ActualOriginalIntegerInputRawAudit.duplicate_selected_pair_is_same
