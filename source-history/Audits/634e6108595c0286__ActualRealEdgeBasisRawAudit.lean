import CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Topology Module
open CannasHarness.Chapter28FiniteVertexRadialCone
open CannasHarness.Chapter28FiniteVAllIncidentEdgeCone
open CannasHarness.Chapter28RealEdgeBasisSupports
open CannasHarness.Chapter28RealEdgeBasisOrthantGerm
open CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
namespace ActualRealEdgeBasisRawAudit
section Local
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  (vertices : Set V) (hV : vertices.Finite) (p : V)
  (hp : p∈(convexHull ℝ vertices).extremePoints ℝ)
  (R : Basis (Fin n) ℝ V) (length : Fin n→ℝ)
  (hLength : ∀i,0<length i)
  (hEdges : HasActualCompleteRealEdgeBasis vertices p R length)
example : V≃L[ℝ](Fin n→ℝ) := actualRealEdgeCoordinates R
example (i j : Fin n) : actualRealEdgeCoordinates R (R i) j=if i=j then 1 else 0 :=
  actualRealEdgeCoordinates_basis R i j
example (x : V) : ∑i : Fin n,actualRealEdgeCoordinates R x i•R i=x :=
  actualRealEdgeCoordinates_expansion R x
example : PointedCone ℝ V := actualRealEdgeCoordinateCone R
example (i : Fin n) : p+length i•R i∈convexHull ℝ vertices :=
  actualCompleteRealEdge_endpoint vertices p R length hEdges i
example (u : V) (hu : u∈actualAllIncidentFaceDirections (convexHull ℝ vertices) p) :
    u∈actualRealEdgeCoordinateCone R :=
  actualCompleteRealEdge_direction_nonnegative vertices p R length hLength hEdges u hu
example (x : V) (hx : x∈convexHull ℝ vertices) :
    ∀i : Fin n,0≤actualRealEdgeCoordinates R (x-p) i :=
  actualCompleteRealEdge_global_supports vertices hV p hp R length hLength hEdges x hx
example : IsOpen (actualRealEdgeSimplexNeighborhood R length p) :=
  actualRealEdgeSimplexNeighborhood_open R length p
example : p∈actualRealEdgeSimplexNeighborhood R length p :=
  actualRealEdgeSimplexNeighborhood_base R length p
example (x : V) (hx : x∈actualRealEdgeSimplexNeighborhood R length p)
    (hc : ∀i : Fin n,0≤actualRealEdgeCoordinates R (x-p) i) : x∈convexHull ℝ vertices :=
  actualRealEdgeBasis_small_orthant_mem R length p vertices hp hLength hEdges x hx hc
example : IsOpen (actualRealEdgeSimplexNeighborhood R length p)∧
    p∈actualRealEdgeSimplexNeighborhood R length p∧
    ∀x∈actualRealEdgeSimplexNeighborhood R length p,
      x∈convexHull ℝ vertices↔∀i : Fin n,0≤actualRealEdgeCoordinates R (x-p) i :=
  actualRealEdgeBasis_orthant_germ R length p vertices hV hp hLength hEdges
example : actualConvexRadialCone (convexHull ℝ vertices) (convex_convexHull ℝ vertices) p hp.1=
    actualRealEdgeCoordinateCone R :=
  actualCompleteRealEdge_radial_cone_eq_coordinates R length p vertices hV hp hLength hEdges
example : IsClosed (actualConvexRadialCone (convexHull ℝ vertices)
    (convex_convexHull ℝ vertices) p hp.1 : Set V) :=
  actualCompleteRealEdge_radial_cone_closed R length p vertices hV hp hLength hEdges
example : ∃U : Set V,IsOpen U∧p∈U∧∀x∈U,x∈convexHull ℝ vertices↔
    ∀i : Fin n,0≤actualRealEdgeCoordinates R (x-p) i :=
  exists_actual_real_edge_basis_orthant_germ R length p vertices hV hp hLength hEdges
end Local
section Global
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  (vertices : Set V) (hV : vertices.Finite)
  (R : (p : ActualFiniteVVertex vertices)→Basis (Fin n) ℝ V)
  (length : ActualFiniteVVertex vertices→Fin n→ℝ)
  (hLength : ∀p i,0<length p i)
  (hEdges : ∀p : ActualFiniteVVertex vertices,
    HasActualCompleteRealEdgeBasis vertices p.val (R p) (length p))
  (hP : (convexHull ℝ vertices).Nonempty)
example : Fintype (ActualFiniteVNormalIndex vertices n) :=
  actualFiniteVNormalIndexFintype vertices hV
example (f : V→L[ℝ]ℝ) : ∃p : V,p∈(convexHull ℝ vertices).extremePoints ℝ∧
    ∀x∈convexHull ℝ vertices,f x≤f p :=
  actualFiniteV_extreme_maximizer vertices hV hP f
example (j : ActualFiniteVNormalIndex vertices n) : V→L[ℝ]ℝ :=
  actualFiniteVRealNormal vertices R j
example (j : ActualFiniteVNormalIndex vertices n) : ℝ := actualFiniteVRealBound vertices R j
example (j : ActualFiniteVNormalIndex vertices n) (x : V) :
    actualFiniteVRealNormal vertices R j x= -actualRealEdgeCoordinates (R j.1) x j.2 :=
  actualFiniteVRealNormal_value vertices R j x
example (j : ActualFiniteVNormalIndex vertices n) (x : V) :
    actualFiniteVRealNormal vertices R j x≤actualFiniteVRealBound vertices R j↔
      0≤actualRealEdgeCoordinates (R j.1) (x-j.1.val) j.2 :=
  actualFiniteVRealNormal_inequality vertices R j x
example : convexHull ℝ vertices={x : V | ∀j : ActualFiniteVNormalIndex vertices n,
    actualFiniteVRealNormal vertices R j x≤actualFiniteVRealBound vertices R j} :=
  actualFiniteVRealHalfspace_carrier vertices hV R length hLength hEdges hP
end Global
section Calibration
-- The zero-dimensional case is genuinely allowed:the constructed U is all of V.
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Basis (Fin 0) ℝ V) (length : Fin 0→ℝ) (p : V) :
    actualRealEdgeSimplexNeighborhood R length p=Set.univ := by
  ext x
  simp [actualRealEdgeSimplexNeighborhood]
-- Complete actual edges,not merely a subset of incident rays,is the real input.
example : actualRealEdgeCoordinates (Pi.basisFun ℝ (Fin 1))
    ((Pi.basisFun ℝ (Fin 1)) 0) 0=1 := by
  simpa using actualRealEdgeCoordinates_basis (Pi.basisFun ℝ (Fin 1)) (0 : Fin 1) 0
-- A half-coordinate real linear functional need not be primitive integral.
theorem half_normal_not_integral : ¬∃z : ℤ,(z : ℝ)=(1/2 : ℝ) := by
  rintro ⟨z,hz⟩
  have h0 : (0 : ℤ)<z := by exact_mod_cast (show (0 : ℝ)<(z : ℝ) by rw [hz];norm_num)
  have h1 : (z : ℤ)<1 := by exact_mod_cast (show (z : ℝ)<(1 : ℝ) by rw [hz];norm_num)
  omega
end Calibration
end ActualRealEdgeBasisRawAudit

#print axioms CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces.ActualFiniteVVertex
#print axioms CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces.ActualFiniteVNormalIndex
#print axioms CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces.actualFiniteVNormalIndexFintype
#print axioms CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces.actualFiniteV_extreme_maximizer
#print axioms CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces.actualFiniteVRealNormal
#print axioms CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces.actualFiniteVRealBound
#print axioms CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces.actualFiniteVRealNormal_value
#print axioms CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces.actualFiniteVRealNormal_inequality
#print axioms CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces.actualFiniteVRealHalfspace_carrier
#print axioms CannasHarness.Chapter28RealEdgeBasisOrthantGerm.actualRealEdgeSimplexNeighborhood
#print axioms CannasHarness.Chapter28RealEdgeBasisOrthantGerm.actualRealEdgeSimplexNeighborhood_open
#print axioms CannasHarness.Chapter28RealEdgeBasisOrthantGerm.actualRealEdgeSimplexNeighborhood_base
#print axioms CannasHarness.Chapter28RealEdgeBasisOrthantGerm.actualRealEdgeBasis_small_orthant_mem
#print axioms CannasHarness.Chapter28RealEdgeBasisOrthantGerm.actualRealEdgeBasis_orthant_germ
#print axioms CannasHarness.Chapter28RealEdgeBasisOrthantGerm.actualCompleteRealEdge_radial_cone_eq_coordinates
#print axioms CannasHarness.Chapter28RealEdgeBasisOrthantGerm.actualCompleteRealEdge_radial_cone_closed
#print axioms CannasHarness.Chapter28RealEdgeBasisOrthantGerm.exists_actual_real_edge_basis_orthant_germ
#print axioms CannasHarness.Chapter28RealEdgeBasisSupports.actualRealEdgeCoordinates
#print axioms CannasHarness.Chapter28RealEdgeBasisSupports.actualRealEdgeCoordinates_basis
#print axioms CannasHarness.Chapter28RealEdgeBasisSupports.actualRealEdgeCoordinates_expansion
#print axioms CannasHarness.Chapter28RealEdgeBasisSupports.actualRealEdgeCoordinateCone
#print axioms CannasHarness.Chapter28RealEdgeBasisSupports.HasActualCompleteRealEdgeBasis
#print axioms CannasHarness.Chapter28RealEdgeBasisSupports.actualCompleteRealEdge_endpoint
#print axioms CannasHarness.Chapter28RealEdgeBasisSupports.actualCompleteRealEdge_direction_nonnegative
#print axioms CannasHarness.Chapter28RealEdgeBasisSupports.actualCompleteRealEdge_global_supports
#print axioms ActualRealEdgeBasisRawAudit.half_normal_not_integral
