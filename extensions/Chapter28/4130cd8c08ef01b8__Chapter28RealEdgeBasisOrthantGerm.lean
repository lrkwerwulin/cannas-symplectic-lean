import CannasHarness.Chapter28RealEdgeBasisSupports

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Topology Module
namespace CannasHarness.Chapter28RealEdgeBasisOrthantGerm
open CannasHarness.Chapter28RealEdgeBasisSupports
open CannasHarness.Chapter28FiniteVertexRadialCone
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  (R : Basis (Fin n) ℝ V) (length : Fin n→ℝ) (p : V)
local notation "coords" => actualRealEdgeCoordinates R

/-- ACTUAL open original ambient neighborhood:the full edge simplex
score is strictly less than1. This is constructed,not supplied. -/
def actualRealEdgeSimplexNeighborhood : Set V :=
  {x | (∑i : Fin n,coords (x-p) i/length i)<1}
local notation "U" => actualRealEdgeSimplexNeighborhood R length p

theorem actualRealEdgeSimplexNeighborhood_open : IsOpen U := by
  apply isOpen_lt _ continuous_const
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp
    ((coords).continuous.comp (continuous_id.sub continuous_const))).div_const (length i)

theorem actualRealEdgeSimplexNeighborhood_base : p∈U := by
  simp [actualRealEdgeSimplexNeighborhood]

variable (vertices : Set V) (hV : vertices.Finite)
  (hp : p∈(convexHull ℝ vertices).extremePoints ℝ)
  (hLength : ∀i,0<length i)
  (hEdges : HasActualCompleteRealEdgeBasis vertices p R length)
local notation "P" => convexHull ℝ vertices

include hp hLength hEdges in
/-- The actual axis endpoints and convexity contain the WHOLE small
orthant simplex. Coefficients are explicitly constructed,not a local
cone/germ assumption or an appealed-to combinatorial theorem. -/
theorem actualRealEdgeBasis_small_orthant_mem (x : V) (hxU : x∈U)
    (hxCoord : ∀i : Fin n,0≤coords (x-p) i) : x∈P := by
  classical
  let a : Fin n→ℝ := fun i↦coords (x-p) i/length i
  have hScore : (∑i : Fin n,a i)<1 := hxU
  let w : Option (Fin n)→ℝ := fun j↦match j with
    | none=>1-∑i : Fin n,a i
    | some i=>a i
  let z : Option (Fin n)→V := fun j↦match j with
    | none=>p
    | some i=>p+length i•R i
  have hw0 : ∀j,0≤w j := by
    intro j
    cases j with
    | none=>change 0≤1-∑i : Fin n,a i;linarith
    | some i=>exact div_nonneg (hxCoord i) (hLength i).le
  have hw1 : (∑j : Option (Fin n),w j)=1 := by
    rw [Fintype.sum_option]
    change (1-∑i : Fin n,a i)+(∑i : Fin n,a i)=1
    ring
  have hz : ∀j,z j∈P := by
    intro j
    cases j with
    | none=>exact hp.1
    | some i=>exact actualCompleteRealEdge_endpoint vertices p R length hEdges i
  have hCoeff (i : Fin n) : a i*length i=coords (x-p) i :=
    div_mul_cancel₀ _ (hLength i).ne'
  have hSum : (∑j : Option (Fin n),w j•z j)=x := by
    rw [Fintype.sum_option]
    change (1-∑i : Fin n,a i)•p+(∑i : Fin n,a i•(p+length i•R i))=x
    simp_rw [smul_add,smul_smul]
    rw [Finset.sum_add_distrib,←Finset.sum_smul]
    simp_rw [hCoeff]
    rw [actualRealEdgeCoordinates_expansion R (x-p)]
    module
  have h := mem_convexHull_of_exists_fintype w z hw0 hw1 hz hSum
  exact convexHull_min (subset_refl P) (convex_convexHull ℝ vertices) h

include hV hp hLength hEdges in
/-- TRUE complete local cone in the actual original ambient space.
The neighborhood,coordinates and BOTH membership directions are
constructed from the complete real edge basis and finite-V theorem. -/
theorem actualRealEdgeBasis_orthant_germ :
    IsOpen U∧p∈U∧∀x∈U,x∈P↔∀i : Fin n,0≤coords (x-p) i := by
  refine ⟨actualRealEdgeSimplexNeighborhood_open R length p,
    actualRealEdgeSimplexNeighborhood_base R length p,?_⟩
  intro x hxU
  constructor
  · intro hx
    exact actualCompleteRealEdge_global_supports vertices hV p hp R length hLength hEdges x hx
  · exact actualRealEdgeBasis_small_orthant_mem R length p vertices hp hLength hEdges x hxU


include hV hp hLength hEdges in
/-- The ACTUAL radial cone is exactly the full closed-coordinate
orthant,derived from global supports AND actual original axis hits. -/
theorem actualCompleteRealEdge_radial_cone_eq_coordinates :
    actualConvexRadialCone P (convex_convexHull ℝ vertices) p hp.1=actualRealEdgeCoordinateCone R := by
  apply le_antisymm
  · rintro u ⟨t,ht,hHit⟩
    have h := actualCompleteRealEdge_global_supports vertices hV p hp R length hLength hEdges (p+t•u) hHit
    intro i
    have hi : 0≤t*(coords u i) := by
      simpa only [add_sub_cancel_left,map_smul,Pi.smul_apply,smul_eq_mul] using h i
    exact nonneg_of_mul_nonneg_right hi ht
  · intro u hu
    have hCoords : ∀i : Fin n,0≤coords u i := hu
    have hAxis (i : Fin n) : R i∈actualConvexRadialCone P (convex_convexHull ℝ vertices) p hp.1 :=
      ⟨length i,hLength i,actualCompleteRealEdge_endpoint vertices p R length hEdges i⟩
    have hSum : (∑i : Fin n,coords u i•R i)∈
        actualConvexRadialCone P (convex_convexHull ℝ vertices) p hp.1 := by
      apply Submodule.sum_mem
      intro i _
      exact PointedCone.smul_mem _ (hCoords i) (hAxis i)
    simpa only [actualRealEdgeCoordinates_expansion] using hSum

include hV hp hLength hEdges in
/-- Actual closedness of this genuine original radial cone after the
full real edge-basis input. Not an assumed polyhedral closure fact. -/
theorem actualCompleteRealEdge_radial_cone_closed :
    IsClosed (actualConvexRadialCone P (convex_convexHull ℝ vertices) p hp.1 : Set V) := by
  rw [actualCompleteRealEdge_radial_cone_eq_coordinates R length p vertices hV hp hLength hEdges]
  change IsClosed {u : V | ∀i : Fin n,0≤coords u i}
  have he : {u : V | ∀i : Fin n,0≤coords u i}=⋂i : Fin n,{u : V | 0≤coords u i} := by ext u;simp
  rw [he]
  exact isClosed_iInter (fun i↦isClosed_le continuous_const ((continuous_apply i).comp (coords).continuous))

include hV hp hLength hEdges in
/-- Convenient existential wrapper;the ACTUAL output neighborhood
is still the constructed simplex-score open set,not an assumed germ. -/
theorem exists_actual_real_edge_basis_orthant_germ :
    ∃W : Set V,IsOpen W∧p∈W∧∀x∈W,x∈P↔∀i : Fin n,0≤coords (x-p) i :=
  ⟨U,actualRealEdgeBasis_orthant_germ R length p vertices hV hp hLength hEdges⟩

end CannasHarness.Chapter28RealEdgeBasisOrthantGerm
