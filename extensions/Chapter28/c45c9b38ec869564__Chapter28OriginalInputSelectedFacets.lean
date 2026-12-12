import CannasHarness.Chapter28OriginalIntegerConstructionInput
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Module Topology
namespace CannasHarness.Chapter28OriginalInputSelectedFacets
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28IntegerEdgesActualNormalGerms
open CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
open CannasHarness.Chapter28StandardLatticeCovectorTransport
open CannasHarness.Chapter28OriginalIntegerConstructionInput
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28VertexActiveSupportBasis
open CannasHarness.Chapter28AnyActiveBasisExtension
variable {n : ℕ}
  (vertices : Set (RealEdgeVector n)) (hV : vertices.Finite)
  (B : (p : ActualFiniteVVertex vertices)→Basis (Fin n) ℤ (IntegerEdgeVector n))
  (length : ActualFiniteVVertex vertices→Fin n→ℝ) (hLength : ∀p i,0<length p i)
  (hEdges : ∀p : ActualFiniteVVertex vertices,
    HasActualCompleteIntegerEdgeBasis vertices p.val (B p) (length p))
  (hP : (convexHull ℝ vertices).Nonempty)
local notation "Gamma" => actualStandardPeriodLattice (n:=n)
local notation "NN" => actualOriginalIntegerLatticeNormal vertices B
local notation "cc" => actualOriginalIntegerLatticeBound vertices B
local notation "PP" => actualOriginalIntegerCovectorCarrier vertices
local notation "II" => ActualFiniteVNormalIndex vertices n

/-- Actual irredundancy is CONSTRUCTED from the now-proved literal
original H carrier. Existing exact minimal-selection proof is reused;
no selected-family/violation witness is input or newly re-proved. -/
def actualOriginalInputFacetSelection :
    ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma NN) cc PP := by
  letI := actualFiniteVNormalIndexFintype (n:=n) vertices hV
  exact actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma NN) cc PP
    (actualOriginalIntegerCovectorCarrier_halfspaces vertices hV B length hLength hEdges hP)
local notation "SS" => actualOriginalInputFacetSelection vertices hV B length hLength hEdges hP

theorem actualOriginalInputFacetSelection_carrier :
    PP=selectedHalfspaceCarrier (actualOriginalNormalEvaluation Gamma NN) cc (SS).indices := (SS).carrier

theorem actualOriginalInputFacetSelection_violation (i : II) (hi : i∈(SS).indices) :
    ∃f : RealEdgeVector n→L[ℝ]ℝ,
      (∀j∈(SS).indices,j≠i→f (NN j).val≤cc j)∧cc i<f (NN i).val :=
  (SS).independent_violation i hi

/-- Actual deduplication of (normal,bound) in the selected ORIGINAL
rows. Independent violation witnesses force injectivity;no pairwise
normal-distinct assumption is added. Raw repeated indices are NOT
falsely claimed to be exactly n. -/
theorem actualOriginalInput_selected_normal_bound_injective :
    Function.Injective (fun i : (SS).indices↦(NN i.val,cc i.val)) := by
  intro i j hPair
  by_contra hn
  have hVal : i.val≠j.val := fun h↦hn (Subtype.ext h)
  obtain ⟨f,hf,hi⟩ := (SS).independent_violation i.val i.property
  have hj := hf j.val j.property (Ne.symm hVal)
  have hN : NN i.val=NN j.val := congrArg Prod.fst hPair
  have hC : cc i.val=cc j.val := congrArg Prod.snd hPair
  change f (NN j.val).val≤cc j.val at hj
  change cc i.val<f (NN i.val).val at hi
  rw [←hN,←hC] at hj
  exact (not_lt_of_ge hj) hi

def actualOriginalInputVertexGerm (p : RealEdgeVector n→L[ℝ]ℝ) (hp : p∈(PP).extremePoints ℝ) :
    ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma PP p :=
  Classical.choice (actualOriginalIntegerCovectorCarrier_hCharts vertices hV B length hLength hEdges p hp)

/-- Membership-preserving original primitive input to the reused
selected-support proof. No primitive assumption is added. -/
theorem actualOriginalInput_selected_primitive (i : II) (_hi : i∈(SS).indices)
    (k : ℤ) (v : Gamma) (h : NN i=k•v) : IsUnit k :=
  actualOriginalIntegerLatticeNormal_primitive vertices B i k v h

/-- A concrete original selected support for each local integral
normal,using the internally constructed native germ. -/
def actualOriginalInputLocalBasisIndex (p : RealEdgeVector n→L[ℝ]ℝ)
    (hp : p∈(PP).extremePoints ℝ) : Fin n→(SS).indices := by
  let A := actualOriginalInputVertexGerm vertices hV B length hLength hEdges p hp
  exact actualSelectedIntegralBasisIndex Gamma NN cc PP SS A.basis A.coordinates A.pairing
    p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ
    (actualOriginalInput_selected_primitive vertices hV B length hLength hEdges hP)

/-- Exact old all-selected-active exhaustion,now with NO hCharts,H,
primitive or selection witness input:all are from original integer edges. -/
theorem actualOriginalInput_selected_active_iff (p : RealEdgeVector n→L[ℝ]ℝ)
    (hp : p∈(PP).extremePoints ℝ) (i : II) :
    i∈actualActiveSupportIndices Gamma NN cc (SS).indices p↔∃j : Fin n,
      (actualOriginalInputLocalBasisIndex vertices hV B length hLength hEdges hP p hp j).val=i := by
  let A := actualOriginalInputVertexGerm vertices hV B length hLength hEdges p hp
  exact actual_vertex_active_support_iff Gamma NN cc PP SS A.basis A.coordinates A.pairing
    p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ
    (actualOriginalInput_selected_primitive vertices hV B length hLength hEdges hP) i

theorem actualOriginalInputLocalBasisIndex_normal (p : RealEdgeVector n→L[ℝ]ℝ)
    (hp : p∈(PP).extremePoints ℝ) (j : Fin n) :
    NN (actualOriginalInputLocalBasisIndex vertices hV B length hLength hEdges hP p hp j).val=
      (actualOriginalInputVertexGerm vertices hV B length hLength hEdges p hp).basis j := by
  let A := actualOriginalInputVertexGerm vertices hV B length hLength hEdges p hp
  exact actualSelectedIntegralBasisIndex_value Gamma NN cc PP SS A.basis A.coordinates A.pairing
    p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ
    (actualOriginalInput_selected_primitive vertices hV B length hLength hEdges hP) j

/-- An actual equivalence with ALL selected active indices,not just
an injective convenient basis sublist. -/
def actualOriginalInputSelectedActiveEquiv (p : RealEdgeVector n→L[ℝ]ℝ)
    (hp : p∈(PP).extremePoints ℝ) :
    Fin n≃{i : II // i∈actualActiveSupportIndices Gamma NN cc (SS).indices p} := by
  let f := actualOriginalInputLocalBasisIndex vertices hV B length hLength hEdges hP p hp
  let F : Fin n→{i : II // i∈actualActiveSupportIndices Gamma NN cc (SS).indices p} :=
    fun j↦⟨(f j).val,(actualOriginalInput_selected_active_iff vertices hV B length hLength hEdges hP p hp (f j).val).mpr ⟨j,rfl⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro i j hij
    let A := actualOriginalInputVertexGerm vertices hV B length hLength hEdges p hp
    apply A.basis.injective
    rw [←actualOriginalInputLocalBasisIndex_normal vertices hV B length hLength hEdges hP p hp i,
      ←actualOriginalInputLocalBasisIndex_normal vertices hV B length hLength hEdges hP p hp j]
    have he := congrArg (fun x : {i : II // i∈actualActiveSupportIndices Gamma NN cc (SS).indices p}↦x.val) hij
    exact congrArg NN he
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (actualOriginalInput_selected_active_iff vertices hV B length hLength hEdges hP p hp i).mp hi
    exact ⟨j,Subtype.ext hj⟩

theorem actualOriginalInputSelectedActiveEquiv_normal (p : RealEdgeVector n→L[ℝ]ℝ)
    (hp : p∈(PP).extremePoints ℝ) (j : Fin n) :
    NN (actualOriginalInputSelectedActiveEquiv vertices hV B length hLength hEdges hP p hp j).val=
      (actualOriginalInputVertexGerm vertices hV B length hLength hEdges p hp).basis j :=
  actualOriginalInputLocalBasisIndex_normal vertices hV B length hLength hEdges hP p hp j

theorem actualOriginalInput_selected_active_card (p : RealEdgeVector n→L[ℝ]ℝ)
    (hp : p∈(PP).extremePoints ℝ) :
    Nat.card {i : II // i∈actualActiveSupportIndices Gamma NN cc (SS).indices p}=n := by
  rw [←Nat.card_congr (actualOriginalInputSelectedActiveEquiv vertices hV B length hLength hEdges hP p hp),
    Nat.card_fin]
end CannasHarness.Chapter28OriginalInputSelectedFacets
