import CannasHarness.Chapter28StandardLatticeCovectorTransport
import CannasHarness.Chapter28AnyActiveBasisExtension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Module Topology
namespace CannasHarness.Chapter28OriginalIntegerConstructionInput
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28IntegerEdgesActualNormalGerms
open CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
open CannasHarness.Chapter28StandardLatticeCovectorTransport
open CannasHarness.Chapter28AnyActiveBasisExtension
variable {n : ℕ}
  (vertices : Set (RealEdgeVector n)) (hV : vertices.Finite)
  (B : (p : ActualFiniteVVertex vertices)→Basis (Fin n) ℤ (IntegerEdgeVector n))
  (length : ActualFiniteVVertex vertices→Fin n→ℝ) (hLength : ∀p i,0<length p i)
  (hEdges : ∀p : ActualFiniteVVertex vertices,
    HasActualCompleteIntegerEdgeBasis vertices p.val (B p) (length p))
local notation "Gamma" => actualStandardPeriodLattice (n:=n)
local notation "Dot" => actualStandardCovectorDot (n:=n)
local notation "P" => convexHull ℝ vertices

/-- The ORIGINAL covector moment carrier under the canonical true
dot pairing,not an unrelated new manifold/polytope. -/
def actualOriginalIntegerCovectorCarrier : Set (RealEdgeVector n→L[ℝ]ℝ) := Dot '' P

theorem actualOriginalIntegerCovectorCarrier_mem (x : RealEdgeVector n) :
    Dot x∈actualOriginalIntegerCovectorCarrier vertices↔x∈P :=
  (Dot).injective.mem_set_image

include hV in
theorem actualOriginalIntegerCovectorCarrier_compact :
    IsCompact (actualOriginalIntegerCovectorCarrier vertices) :=
  (hV.isCompact_convexHull ℝ).image (Dot).continuous

/-- Same actual integer rows,now elements of the actual original
subgroup Gamma used by the native monomial/reduction construction. -/
def actualOriginalIntegerLatticeNormal (j : ActualFiniteVNormalIndex vertices n) : Gamma :=
  actualStandardPeriodLatticeEquiv (actualFiniteVIntegerNormal vertices B j)

def actualOriginalIntegerLatticeBound (j : ActualFiniteVNormalIndex vertices n) : ℝ :=
  actualFiniteVIntegerBound vertices B j

theorem actualOriginalIntegerLatticeNormal_evaluation (j : ActualFiniteVNormalIndex vertices n)
    (x : RealEdgeVector n) :
    Dot x (actualOriginalIntegerLatticeNormal vertices B j).val=
      actualIntegerRealDot (actualFiniteVIntegerNormal vertices B j) x := by
  rw [actualOriginalIntegerLatticeNormal,actualStandardPeriodLatticeEquiv_value,
    actualStandardCovectorDot_integer]

/-- Actual subgroup primitivity is DERIVED by the proven exact lattice
equivalence;no new primitive-normal input is made. -/
theorem actualOriginalIntegerLatticeNormal_primitive (j : ActualFiniteVNormalIndex vertices n)
    (k : ℤ) (v : Gamma) (h : actualOriginalIntegerLatticeNormal vertices B j=k•v) : IsUnit k := by
  apply actualFiniteVIntegerNormal_primitive vertices B j k (actualStandardPeriodLatticeEquiv.symm v)
  have he := congrArg (actualStandardPeriodLatticeEquiv (n:=n)).symm h
  simpa only [actualOriginalIntegerLatticeNormal,LinearEquiv.symm_apply_apply,map_smul] using he

include hV hLength hEdges in
/-- Literal original D*-valued finite-H interface for the native
construction,derived from actual finite-V integer edge data. -/
theorem actualOriginalIntegerCovectorCarrier_halfspaces (hP : (P).Nonempty) :
    actualOriginalIntegerCovectorCarrier vertices=
      {f : RealEdgeVector n→L[ℝ]ℝ | ∀j : ActualFiniteVNormalIndex vertices n,
        f (actualOriginalIntegerLatticeNormal vertices B j).val≤actualOriginalIntegerLatticeBound vertices B j} := by
  ext f
  obtain ⟨x,rfl⟩ := (Dot).surjective f
  rw [actualOriginalIntegerCovectorCarrier_mem]
  have h := actualFiniteVIntegerHalfspace_carrier vertices hV B length hLength hEdges hP
  apply (Set.ext_iff.mp h x).trans
  exact forall_congr' (fun j↦by rw [actualOriginalIntegerLatticeNormal_evaluation];rfl)

include hV hLength hEdges in
/-- The exact OLD native original normal-germ type is now genuinely
constructed from a true original integer-edge vertex. No hCharts input. -/
theorem exists_actual_original_integer_vertex_germ (p : ActualFiniteVVertex vertices) :
    Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma
      (actualOriginalIntegerCovectorCarrier vertices) (Dot p.val)) := by
  obtain ⟨U,hU,hpU,hG,_⟩ := exists_actual_integer_edge_normal_germ vertices hV p.val p.property
    (B p) (length p) (hLength p) (hEdges p)
  refine ⟨⟨actualStandardLatticeBasis (actualIntegerOutwardBasis (B p)),
    actualOriginalIntegerNormalCoordinates (B p),actualOriginalIntegerNormalCoordinates_pairing (B p),
    Dot '' U,(Dot).isOpenMap _ hU,⟨p.val,hpU,rfl⟩,?_⟩⟩
  intro f hf
  obtain ⟨x,hx,rfl⟩ := hf
  rw [actualOriginalIntegerCovectorCarrier_mem,hG x hx]
  apply forall_congr'
  intro i
  rw [map_sub,Pi.sub_apply,actualOriginalIntegerNormalCoordinates_dot,
    actualOriginalIntegerNormalCoordinates_dot]
  exact sub_nonpos.symm

include hV hLength hEdges in
/-- ALL actual extreme points of the actual original covector carrier
receive true native integral orthant germs,via actual extreme-point
transport under the same canonical dual comparison. -/
theorem actualOriginalIntegerCovectorCarrier_hCharts :
    ∀f∈(actualOriginalIntegerCovectorCarrier vertices).extremePoints ℝ,
      Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma
        (actualOriginalIntegerCovectorCarrier vertices) f) := by
  intro f hf
  have he := image_extremePoints (𝕜:=ℝ) Dot P
  change f∈(Dot '' P).extremePoints ℝ at hf
  rw [←he] at hf
  obtain ⟨p,hp,rfl⟩ := hf
  exact exists_actual_original_integer_vertex_germ vertices hV B length hLength hEdges ⟨p,hp⟩
end CannasHarness.Chapter28OriginalIntegerConstructionInput
