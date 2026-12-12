import CannasHarness.Chapter28IntegerEdgesActualNormalGerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Topology Module
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28IntegerEdgesActualNormalGerms
open CannasHarness.Chapter28RealEdgeBasisSupports
open CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
namespace ActualIntegerEdgeNormalRawAudit
section Basis
variable {n : ℕ} (B : Basis (Fin n) ℤ (IntegerEdgeVector n))
example : actualIntegerEdgeMatrix B*actualIntegerEdgeInverse B=1 := actualIntegerEdgeMatrix_inverse B
example : actualIntegerEdgeInverse B*actualIntegerEdgeMatrix B=1 := actualIntegerEdgeInverse_matrix B
example : actualIntegerEdgeRealMatrix B*actualIntegerEdgeRealInverse B=1 := actualIntegerEdgeRealMatrix_inverse B
example : actualIntegerEdgeRealInverse B*actualIntegerEdgeRealMatrix B=1 := actualIntegerEdgeRealInverse_matrix B
example : RealEdgeVector n≃ₗ[ℝ]RealEdgeVector n := actualIntegerEdgeRealEquiv B
example : Basis (Fin n) ℝ (RealEdgeVector n) := actualIntegerEdgeRealBasis B
example (i : Fin n) : actualIntegerEdgeRealBasis B i=actualIntegerVectorCast (B i) :=
  actualIntegerEdgeRealBasis_value B i
example (z : IntegerEdgeVector n) : actualIntegerVectorCast z=
    ∑i : Fin n,(B.repr z i : ℝ)•actualIntegerEdgeRealBasis B i := actualIntegerVectorCast_expansion B z
example (z : IntegerEdgeVector n) (i : Fin n) :
    (actualIntegerEdgeRealBasis B).repr (actualIntegerVectorCast z) i=(B.repr z i : ℝ) :=
  actualIntegerEdgeRealBasis_repr B z i
example : IntegerEdgeVector n≃ₗ[ℤ]Module.Dual ℤ (IntegerEdgeVector n) := actualIntegerDotEquiv
example (a z : IntegerEdgeVector n) : actualIntegerDotEquiv a z=∑i : Fin n,a i*z i :=
  actualIntegerDotEquiv_value a z
example : Basis (Fin n) ℤ (IntegerEdgeVector n) := actualIntegerOutwardBasis B
example (i j : Fin n) : (∑k : Fin n,actualIntegerOutwardBasis B i k*B j k)=
    -(if j=i then (1 : ℤ) else 0) := actualIntegerOutwardBasis_pairing B i j
example (i : Fin n) : IsActualPrimitiveIntegerVector (actualIntegerOutwardBasis B i) :=
  actualIntegerOutwardBasis_primitive B i
example (i j : Fin n) : actualIntegerRealDot (actualIntegerOutwardBasis B i)
    (actualIntegerEdgeRealBasis B j)= -(if j=i then (1 : ℝ) else 0) :=
  actualIntegerOutwardBasis_real_pairing B i j
example (i : Fin n) (x : RealEdgeVector n) :
    actualIntegerRealDot (actualIntegerOutwardBasis B i) x=
      -actualRealEdgeCoordinates (actualIntegerEdgeRealBasis B) x i :=
  actualIntegerOutwardBasis_real_coordinate B i x
example (i : Fin n) (p x : RealEdgeVector n) :
    actualIntegerRealDot (actualIntegerOutwardBasis B i) x≤
      actualIntegerRealDot (actualIntegerOutwardBasis B i) p↔
        0≤actualRealEdgeCoordinates (actualIntegerEdgeRealBasis B) (x-p) i :=
  actualIntegerOutwardBasis_inequality B i p x
end Basis
section OriginalLocal
variable {n : ℕ} (vertices : Set (RealEdgeVector n)) (hV : vertices.Finite)
  (p : RealEdgeVector n) (hp : p∈(convexHull ℝ vertices).extremePoints ℝ)
  (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) (length : Fin n→ℝ) (hLength : ∀i,0<length i)
  (hEdges : HasActualCompleteIntegerEdgeBasis vertices p B length)
-- No real-basis,primitive normal,germ,H or hCharts assumption appears.
example : HasActualCompleteRealEdgeBasis vertices p (actualIntegerEdgeRealBasis B) length :=
  actualIntegerEdges_real_complete vertices p B length hEdges
example : ∃U : Set (RealEdgeVector n),IsOpen U∧p∈U∧
    (∀x∈U,x∈convexHull ℝ vertices↔∀i : Fin n,
      actualIntegerRealDot (actualIntegerOutwardBasis B i) x≤
        actualIntegerRealDot (actualIntegerOutwardBasis B i) p)∧
    ∀i : Fin n,IsActualPrimitiveIntegerVector (actualIntegerOutwardBasis B i) :=
  exists_actual_integer_edge_normal_germ vertices hV p hp B length hLength hEdges
end OriginalLocal
section OriginalGlobal
variable {n : ℕ} (vertices : Set (RealEdgeVector n)) (hV : vertices.Finite)
  (B : (p : ActualFiniteVVertex vertices)→Basis (Fin n) ℤ (IntegerEdgeVector n))
  (length : ActualFiniteVVertex vertices→Fin n→ℝ) (hLength : ∀p i,0<length p i)
  (hEdges : ∀p : ActualFiniteVVertex vertices,
    HasActualCompleteIntegerEdgeBasis vertices p.val (B p) (length p))
  (hP : (convexHull ℝ vertices).Nonempty)
example : Fintype (ActualFiniteVNormalIndex vertices n) := actualFiniteVNormalIndexFintype vertices hV
example (j : ActualFiniteVNormalIndex vertices n) : IntegerEdgeVector n := actualFiniteVIntegerNormal vertices B j
example (j : ActualFiniteVNormalIndex vertices n) : IsActualPrimitiveIntegerVector (actualFiniteVIntegerNormal vertices B j) :=
  actualFiniteVIntegerNormal_primitive vertices B j
example (j : ActualFiniteVNormalIndex vertices n) : actualIntegerRealDot (actualFiniteVIntegerNormal vertices B j)=
    actualFiniteVRealNormal vertices (fun p↦actualIntegerEdgeRealBasis (B p)) j :=
  actualFiniteVIntegerNormal_real vertices B j
example : convexHull ℝ vertices={x : RealEdgeVector n | ∀j : ActualFiniteVNormalIndex vertices n,
    actualIntegerRealDot (actualFiniteVIntegerNormal vertices B j) x≤actualFiniteVIntegerBound vertices B j} :=
  actualFiniteVIntegerHalfspace_carrier vertices hV B length hLength hEdges hP
end OriginalGlobal
section Calibrations
-- Signed outward vs inward is exact negative identity,not an untracked convention.
example {n : ℕ} (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) (i : Fin n) :
    actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualIntegerEdgeRealBasis B i)= -1 := by
  simpa using actualIntegerOutwardBasis_real_pairing B i i
-- Actual primitive lattice normal cannot secretly be twice another integer vector.
theorem actual_outward_not_twice {n : ℕ} (B : Basis (Fin n) ℤ (IntegerEdgeVector n))
    (i : Fin n) (z : IntegerEdgeVector n) : actualIntegerOutwardBasis B i≠(2 : ℤ)•z := by
  intro h
  have hu := actualIntegerOutwardBasis_primitive B i 2 z h
  exact (by decide : ¬((2 : ℤ)∣1)) (isUnit_iff_dvd_one.mp hu)
-- Unchanged pointwise standard lattice injection is actually injective.
theorem actual_integer_cast_injective {n : ℕ} : Function.Injective (actualIntegerVectorCast (n:=n)) := by
  intro z w h
  ext i
  have hi := congr_fun h i
  change (z i : ℝ)=(w i : ℝ) at hi
  exact_mod_cast hi
end Calibrations
end ActualIntegerEdgeNormalRawAudit

#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.IntegerEdgeVector
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.RealEdgeVector
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerVectorCast
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeMatrix
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeInverse
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeMatrix_inverse
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeInverse_matrix
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeRealMatrix
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeRealInverse
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeRealMatrix_inverse
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeRealInverse_matrix
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeRealEquiv
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeRealBasis
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeRealBasis_value
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerVectorCast_expansion
#print axioms CannasHarness.Chapter28IntegerEdgeRealExtension.actualIntegerEdgeRealBasis_repr
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.HasActualCompleteIntegerEdgeBasis
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.actualIntegerEdges_real_complete
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.actualIntegerOutwardBasis_real_coordinate
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.actualIntegerOutwardBasis_inequality
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.exists_actual_integer_edge_normal_germ
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.actualFiniteVIntegerNormal
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.actualFiniteVIntegerBound
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.actualFiniteVIntegerNormal_primitive
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.actualFiniteVIntegerNormal_real
#print axioms CannasHarness.Chapter28IntegerEdgesActualNormalGerms.actualFiniteVIntegerHalfspace_carrier
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerDotEquiv
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerDotEquiv_value
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerOutwardBasis
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerOutwardBasis_dot
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerOutwardBasis_pairing
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.IsActualPrimitiveIntegerVector
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerBasis_primitive
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerOutwardBasis_primitive
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerRealDot
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerRealDot_value
#print axioms CannasHarness.Chapter28IntegerPrimitiveDualNormals.actualIntegerOutwardBasis_real_pairing
#print axioms ActualIntegerEdgeNormalRawAudit.actual_outward_not_twice
#print axioms ActualIntegerEdgeNormalRawAudit.actual_integer_cast_injective
