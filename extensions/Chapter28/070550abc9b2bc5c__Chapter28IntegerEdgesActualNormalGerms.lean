import CannasHarness.Chapter28IntegerPrimitiveDualNormals
import CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Topology Module
namespace CannasHarness.Chapter28IntegerEdgesActualNormalGerms
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28RealEdgeBasisSupports
open CannasHarness.Chapter28RealEdgeBasisOrthantGerm
open CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
variable {n : ℕ}
/-- Direct ORIGINAL integer-edge input in standard R^n/Z^n:the listed
whole actual nondegenerate extreme segment faces exhaust all edges
at p,and the unscaled directions form the GIVEN true Z-basis.
No real basis,local cone,facet/normal or hCharts is supplied. -/
def HasActualCompleteIntegerEdgeBasis (vertices : Set (RealEdgeVector n)) (p : RealEdgeVector n)
    (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) (length : Fin n→ℝ) : Prop :=
  ∀F : Set (RealEdgeVector n),
    (IsExtreme ℝ (convexHull ℝ vertices) F∧
      (∃a b : RealEdgeVector n,a≠b∧F=segment ℝ a b)∧p∈F)↔
    ∃i : Fin n,F=segment ℝ p (p+length i•actualIntegerVectorCast (B i))

theorem actualIntegerEdges_real_complete (vertices : Set (RealEdgeVector n)) (p : RealEdgeVector n)
    (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) (length : Fin n→ℝ)
    (hEdges : HasActualCompleteIntegerEdgeBasis vertices p B length) :
    HasActualCompleteRealEdgeBasis vertices p (actualIntegerEdgeRealBasis B) length := by
  simpa only [HasActualCompleteIntegerEdgeBasis,HasActualCompleteRealEdgeBasis,
    actualIntegerEdgeRealBasis_value] using hEdges

/-- Literal INTEGER outward normals agree with the REAL negative
edge-coordinate supports on the entire ambient space,not only axes. -/
theorem actualIntegerOutwardBasis_real_coordinate (B : Basis (Fin n) ℤ (IntegerEdgeVector n))
    (i : Fin n) (x : RealEdgeVector n) :
    actualIntegerRealDot (actualIntegerOutwardBasis B i) x=
      -actualRealEdgeCoordinates (actualIntegerEdgeRealBasis B) x i := by
  let R := actualIntegerEdgeRealBasis B
  calc
    actualIntegerRealDot (actualIntegerOutwardBasis B i) x=
        actualIntegerRealDot (actualIntegerOutwardBasis B i)
          (∑j : Fin n,actualRealEdgeCoordinates R x j•R j) := by
      rw [actualRealEdgeCoordinates_expansion]
    _=∑j : Fin n,actualRealEdgeCoordinates R x j*(-(if j=i then (1 : ℝ) else 0)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      change actualRealEdgeCoordinates R x j*
        actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualIntegerEdgeRealBasis B j)=_
      rw [actualIntegerOutwardBasis_real_pairing]
    _= -actualRealEdgeCoordinates (actualIntegerEdgeRealBasis B) x i := by simp [mul_neg,R]

theorem actualIntegerOutwardBasis_inequality (B : Basis (Fin n) ℤ (IntegerEdgeVector n))
    (i : Fin n) (p x : RealEdgeVector n) :
    actualIntegerRealDot (actualIntegerOutwardBasis B i) x≤
      actualIntegerRealDot (actualIntegerOutwardBasis B i) p↔
        0≤actualRealEdgeCoordinates (actualIntegerEdgeRealBasis B) (x-p) i := by
  rw [actualIntegerOutwardBasis_real_coordinate,actualIntegerOutwardBasis_real_coordinate,
    map_sub,Pi.sub_apply]
  constructor <;> intro h <;> linarith

/-- The actual LOCAL normal germ is DERIVED directly from original
integer-edge input. U is internally the true simplex-score open set.
Full integer normal basis and primitivity are constructed suppliers. -/
theorem exists_actual_integer_edge_normal_germ (vertices : Set (RealEdgeVector n))
    (hV : vertices.Finite) (p : RealEdgeVector n)
    (hp : p∈(convexHull ℝ vertices).extremePoints ℝ)
    (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) (length : Fin n→ℝ)
    (hLength : ∀i,0<length i)
    (hEdges : HasActualCompleteIntegerEdgeBasis vertices p B length) :
    ∃U : Set (RealEdgeVector n),IsOpen U∧p∈U∧
      (∀x∈U,x∈convexHull ℝ vertices↔∀i : Fin n,
        actualIntegerRealDot (actualIntegerOutwardBasis B i) x≤
          actualIntegerRealDot (actualIntegerOutwardBasis B i) p)∧
      ∀i : Fin n,IsActualPrimitiveIntegerVector (actualIntegerOutwardBasis B i) := by
  have h := actualRealEdgeBasis_orthant_germ (actualIntegerEdgeRealBasis B) length p vertices hV hp
    hLength (actualIntegerEdges_real_complete vertices p B length hEdges)
  refine ⟨actualRealEdgeSimplexNeighborhood (actualIntegerEdgeRealBasis B) length p,h.1,h.2.1,?_,
    actualIntegerOutwardBasis_primitive B⟩
  intro x hx
  rw [h.2.2 x hx]
  exact forall_congr' (fun i↦(actualIntegerOutwardBasis_inequality B i p x).symm)

section FiniteH
variable (vertices : Set (RealEdgeVector n)) (hV : vertices.Finite)
  (B : (p : ActualFiniteVVertex vertices)→Basis (Fin n) ℤ (IntegerEdgeVector n))
  (length : ActualFiniteVVertex vertices→Fin n→ℝ)
  (hLength : ∀p i,0<length p i)
  (hEdges : ∀p : ActualFiniteVVertex vertices,
    HasActualCompleteIntegerEdgeBasis vertices p.val (B p) (length p))

/-- Literal finitely indexed ORIGINAL lattice normals,not merely real
functionals relabeled integral. Each vertex block is a full Z-basis. -/
def actualFiniteVIntegerNormal (j : ActualFiniteVNormalIndex vertices n) : IntegerEdgeVector n :=
  actualIntegerOutwardBasis (B j.1) j.2

def actualFiniteVIntegerBound (j : ActualFiniteVNormalIndex vertices n) : ℝ :=
  actualIntegerRealDot (actualFiniteVIntegerNormal vertices B j) j.1.val

theorem actualFiniteVIntegerNormal_primitive (j : ActualFiniteVNormalIndex vertices n) :
    IsActualPrimitiveIntegerVector (actualFiniteVIntegerNormal vertices B j) :=
  actualIntegerOutwardBasis_primitive (B j.1) j.2

theorem actualFiniteVIntegerNormal_real (j : ActualFiniteVNormalIndex vertices n) :
    actualIntegerRealDot (actualFiniteVIntegerNormal vertices B j)=
      actualFiniteVRealNormal vertices (fun p↦actualIntegerEdgeRealBasis (B p)) j := by
  ext x
  exact actualIntegerOutwardBasis_real_coordinate (B j.1) j.2 x

include hV hLength hEdges in
/-- ORIGINAL finite-V polytope is the genuine FINITE integer-normal
H intersection,derived from integer edge bases at actual vertices.
No original integral extension,finite-H or local normal germ input. -/
theorem actualFiniteVIntegerHalfspace_carrier (hP : (convexHull ℝ vertices).Nonempty) :
    convexHull ℝ vertices={x : RealEdgeVector n | ∀j : ActualFiniteVNormalIndex vertices n,
      actualIntegerRealDot (actualFiniteVIntegerNormal vertices B j) x≤
        actualFiniteVIntegerBound vertices B j} := by
  have hCarrier := actualFiniteVRealHalfspace_carrier vertices hV (fun p↦actualIntegerEdgeRealBasis (B p))
    length hLength (fun p↦actualIntegerEdges_real_complete vertices p.val (B p) (length p) (hEdges p)) hP
  ext x
  apply (Set.ext_iff.mp hCarrier x).trans
  apply forall_congr'
  intro j
  simp only [actualFiniteVRealBound,←actualFiniteVIntegerNormal_real,
    actualFiniteVIntegerBound]
end FiniteH
end CannasHarness.Chapter28IntegerEdgesActualNormalGerms
