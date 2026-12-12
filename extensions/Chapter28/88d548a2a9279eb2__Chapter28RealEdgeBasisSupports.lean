import CannasHarness.Chapter28FiniteVAllIncidentEdgeCone
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! From a COMPLETE actual global edge basis to genuine global
support inequalities. No local cone or normal-germ witness is input.
The real-basis helper is separated from the later original integral
basis-extension bridge;it is not claimed to close literal Def28.1 yet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Topology Module
namespace CannasHarness.Chapter28RealEdgeBasisSupports
open CannasHarness.Chapter28FiniteVertexRadialCone
open CannasHarness.Chapter28FiniteVAllIncidentEdgeCone
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- ACTUAL full ambient continuous coordinates,from a REAL basis.
Finite-dimensionality is derived from the finite basis,not supplied. -/
def actualRealEdgeCoordinates (R : Basis (Fin n) ℝ V) : V≃L[ℝ](Fin n→ℝ) := by
  letI : FiniteDimensional ℝ V :=
    FiniteDimensional.of_injective R.equivFun.toLinearMap R.equivFun.injective
  exact R.equivFunL

theorem actualRealEdgeCoordinates_basis (R : Basis (Fin n) ℝ V) (i j : Fin n) :
    actualRealEdgeCoordinates R (R i) j=if i=j then 1 else 0 := by
  change R.repr (R i) j=if i=j then 1 else 0
  rw [Basis.repr_self,Finsupp.single_apply]

theorem actualRealEdgeCoordinates_expansion (R : Basis (Fin n) ℝ V) (x : V) :
    ∑i : Fin n,actualRealEdgeCoordinates R x i•R i=x := R.sum_repr x

/-- The native cone of nonnegative coordinates of the REAL full basis. -/
def actualRealEdgeCoordinateCone (R : Basis (Fin n) ℝ V) : PointedCone ℝ V :=
  PointedCone.ofConeComb {x : V | ∀i,0≤actualRealEdgeCoordinates R x i}
    ⟨0,by simp⟩ (by
      intro x hx y hy a ha b hb i
      change 0≤actualRealEdgeCoordinates R (a•x+b•y) i
      rw [map_add,map_smul,map_smul]
      exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)))

variable (vertices : Set V) (hV : vertices.Finite) (p : V)
  (hp : p∈(convexHull ℝ vertices).extremePoints ℝ)
  (R : Basis (Fin n) ℝ V) (length : Fin n→ℝ) (hLength : ∀i,0<length i)
local notation "P" => convexHull ℝ vertices
local notation "coords" => actualRealEdgeCoordinates R
local notation "axes" => (fun i : Fin n↦segment ℝ p (p+length i•R i))

/-- Exact complete global edge condition,NOT a supplied local cone.
The family exhausts ALL actual whole nondegenerate extreme segment
faces containing p,and every listed axis really is such a face. -/
def HasActualCompleteRealEdgeBasis : Prop :=
  ∀F : Set V,(IsExtreme ℝ P F∧(∃a b : V,a≠b∧F=segment ℝ a b)∧p∈F)↔
    ∃i : Fin n,F=axes i

variable (hEdges : HasActualCompleteRealEdgeBasis vertices p R length)

include hEdges in
theorem actualCompleteRealEdge_endpoint (i : Fin n) : p+length i•R i∈P := by
  have h := (hEdges (axes i)).mpr ⟨i,rfl⟩
  exact h.1.subset (right_mem_segment ℝ p _)

include hLength hEdges in
/-- ALL authentic incident-face directions have nonnegative real
basis coordinates,using the complete GLOBAL edge condition. -/
theorem actualCompleteRealEdge_direction_nonnegative (u : V)
    (hu : u∈actualAllIncidentFaceDirections P p) :
    u∈actualRealEdgeCoordinateCone R := by
  classical
  obtain ⟨F,hF,hSegment,hpF,x,hxF,rfl⟩ := hu
  obtain ⟨i,hEq⟩ := (hEdges F).mp ⟨hF,hSegment,hpF⟩
  rw [hEq] at hxF
  change x∈segment ℝ p (p+length i•R i) at hxF
  rw [segment_eq_image'] at hxF
  obtain ⟨t,ht,hxt⟩ := hxF
  have hDisp : x-p=(t*length i)•R i := by
    rw [←hxt]
    simp only [add_sub_cancel_left,smul_smul]
  intro j
  rw [hDisp,map_smul,Pi.smul_apply,actualRealEdgeCoordinates_basis]
  by_cases he : i=j
  · simp only [if_pos he,smul_eq_mul,mul_one]
    exact mul_nonneg ht.1 (hLength i).le
  · simp only [if_neg he,smul_zero,le_refl]

include hV hp hLength hEdges in
/-- GENUINE global support inequalities from finite-V vertex geometry,
not from assuming the desired orthant germ. -/
theorem actualCompleteRealEdge_global_supports (x : V) (hx : x∈P) :
    ∀i : Fin n,0≤coords (x-p) i := by
  have hCone : actualConvexRadialCone P (convex_convexHull ℝ vertices) p hp.1≤
      actualRealEdgeCoordinateCone R := by
    rw [actual_finite_v_vertex_radial_cone_generated_by_all_incident_faces vertices hV p hp]
    apply Submodule.span_le.mpr
    exact fun u hu↦actualCompleteRealEdge_direction_nonnegative vertices p R length hLength hEdges u hu
  have h : x-p∈actualConvexRadialCone P (convex_convexHull ℝ vertices) p hp.1 :=
    ⟨1,by norm_num,by simpa using hx⟩
  exact hCone h

end CannasHarness.Chapter28RealEdgeBasisSupports
