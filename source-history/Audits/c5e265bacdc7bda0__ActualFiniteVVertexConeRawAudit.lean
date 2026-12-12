import CannasHarness.Chapter28FiniteVAllIncidentEdgeCone

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Topology
namespace ActualFiniteVVertexConeRawAudit
open CannasHarness.Chapter28FiniteVertexConeBase
open CannasHarness.Chapter28FiniteVertexRadialCone
open CannasHarness.Chapter28FiniteVertexBaseEdges
open CannasHarness.Chapter28FiniteVAllIncidentEdgeCone
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (vertices : Set V) (hV : vertices.Finite) (p : V)
  (hp : p∈(convexHull ℝ vertices).extremePoints ℝ)
local notation "P" => convexHull ℝ vertices
local notation "A0" => actualFiniteVertexSupport vertices hV p hp
local notation "B" => actualFiniteVertexConeBase vertices p A0
local notation "C" => actualFiniteVertexDirectionCone vertices p A0

example : p∉convexHull ℝ (vertices\{p}) := actual_finite_vertex_not_mem_other_hull vertices p hp
example : (A0).height p<(A0).gap := (A0).vertex_lt
example (v : V) (hv : v∈vertices\{p}) : 0<(A0).height (v-p) := actualFiniteVertexSupport_positive vertices p A0 v hv
example (v : V) (hv : v∈vertices\{p}) : (A0).height (actualNormalizeVertexDirection vertices p A0 v)=1 := actualNormalizeVertexDirection_height vertices p A0 v hv
example : IsCompact B := actualFiniteVertexConeBase_compact vertices p A0 hV
example (b : V) (hb : b∈B) : (A0).height b=1 := actualFiniteVertexConeBase_height vertices p A0 b hb
example : ((B).extremePoints ℝ).Finite := actualFiniteVertexConeBase_extreme_finite vertices p A0 hV
example : convexHull ℝ ((B).extremePoints ℝ)=B := actualFiniteVertexConeBase_extreme_hull vertices p A0 hV
example (x : V) (hx : x∈P) : x-p∈C := actualFiniteVertexDirectionCone_mem vertices p A0 x hx
example (x : V) (hx : x∈P) (hxp : x≠p) : 0<(A0).height (x-p)∧actualNormalizeVertexDirection vertices p A0 x∈B := actualFiniteVertexDirectionCone_normalize vertices p A0 x hx hxp
example : C=actualConvexRadialCone P (convex_convexHull ℝ vertices) p hp.1 := actualFiniteVertexDirectionCone_eq_radial vertices p A0 hp.1
example (b : V) (hb : b∈B) : ∃t : ℝ,0<t∧p+t•b∈P := actualFiniteVertexConeBase_radial vertices p A0 hp.1 b hb
example (b : V) (hb : b∈(B).extremePoints ℝ) : IsExtreme ℝ P (actualVertexBaseRayFace vertices p A0 b) := actualVertexBaseRayFace_extreme vertices p A0 b hb
example (b : V) (hb : b∈(B).extremePoints ℝ) :
    ∃s : ℝ,0<s∧p+s•b∈P∧actualVertexBaseRayFace vertices p A0 b=segment ℝ p (p+s•b)∧p≠p+s•b∧IsExtreme ℝ P (segment ℝ p (p+s•b)) :=
  actualFiniteVertexBase_extreme_gives_original_edge vertices p A0 hV hp.1 b hb
example : C=PointedCone.hull ℝ (actualAllIncidentEdgeDirections P p) := actualFiniteVertexDirectionCone_eq_all_edgeCone vertices p A0 hV hp.1
example : actualConvexRadialCone P (convex_convexHull ℝ vertices) p hp.1=PointedCone.hull ℝ (actualAllIncidentEdgeDirections P p) :=
  actual_finite_v_vertex_radial_cone_generated_by_all_edges vertices hV p hp
example (x : V) (hx : x∈P) : ∃w : V→₀ℝ,(w.support : Set V)⊆actualAllIncidentEdgeDirections P p∧(∀u,0≤w u)∧w.sum (fun u c↦c•u)=x-p :=
  actual_finite_v_vertex_displacement_edge_combination vertices hV p hp x hx
example (u : V) (hu : u∈C) : ∃t : ℝ,0<t∧p+t•u∈P := actualFiniteVertexDirectionCone_le_radial vertices p A0 hp.1 hu

/-- A proper short subsegment is NOT silently treated as a whole edge. -/
theorem short_subsegment_not_actual_edge : ¬IsExtreme ℝ (Icc (0 : ℝ) 2) (segment ℝ 0 1) := by
  intro h
  have hz : (1 : ℝ)∈segment ℝ 0 1 := right_mem_segment ℝ _ _
  have hs : (1 : ℝ)∈openSegment ℝ 2 0 :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by norm_num [smul_eq_mul]⟩
  have h2 := h.left_mem_of_mem_openSegment (show (2 : ℝ)∈Icc 0 2 by norm_num)
    (show (0 : ℝ)∈Icc 0 2 by norm_num) hz hs
  rw [segment_eq_Icc (by norm_num : (0 : ℝ)≤1)] at h2
  norm_num at h2

/-- Genuine singleton has no fake nondegenerate whole incident edge. -/
theorem singleton_no_actual_edge : actualAllIncidentEdgeDirections ({(0 : ℝ)} : Set ℝ) 0=∅ := by
  ext u
  constructor
  · rintro ⟨q,hq,_hu,hF⟩
    have hq0 : q=0 := mem_singleton_iff.mp (hF.subset (right_mem_segment ℝ 0 q))
    exact hq hq0.symm
  · intro hu
    exact False.elim hu

example : actualAllIncidentEdgeDirections ({(0 : ℝ)} : Set ℝ) 0=∅ := singleton_no_actual_edge
example : ¬IsExtreme ℝ (Icc (0 : ℝ) 2) (segment ℝ 0 1) := short_subsegment_not_actual_edge
example : let T : Set (Fin 0→ℝ) := {0};
    let h0 : (0 : Fin 0→ℝ)∈(convexHull ℝ T).extremePoints ℝ := by simp [T,convexHull_singleton,extremePoints_singleton];
    actualConvexRadialCone (convexHull ℝ T) (convex_convexHull ℝ T) 0 h0.1=
      PointedCone.hull ℝ (actualAllIncidentEdgeDirections (convexHull ℝ T) 0) := by
  dsimp only
  exact actual_finite_v_vertex_radial_cone_generated_by_all_edges {0} (finite_singleton 0) 0 (by simp [convexHull_singleton,extremePoints_singleton])


example : actualConvexRadialCone P (convex_convexHull ℝ vertices) p hp.1=
    PointedCone.hull ℝ (actualAllIncidentFaceDirections P p) :=
  actual_finite_v_vertex_radial_cone_generated_by_all_incident_faces vertices hV p hp
example (x : V) (hx : x∈P) : ∃w : V→₀ℝ,(w.support : Set V)⊆actualAllIncidentFaceDirections P p∧
    (∀u,0≤w u)∧w.sum (fun u c↦c•u)=x-p :=
  actual_finite_v_vertex_displacement_incident_face_combination vertices hV p hp x hx

end ActualFiniteVVertexConeRawAudit

#print axioms CannasHarness.Chapter28FiniteVAllIncidentEdgeCone.actualAllIncidentEdgeDirections
#print axioms CannasHarness.Chapter28FiniteVAllIncidentEdgeCone.actualFiniteVertexBase_extreme_mem_edgeCone
#print axioms CannasHarness.Chapter28FiniteVAllIncidentEdgeCone.actualFiniteVertexDirectionCone_eq_all_edgeCone
#print axioms CannasHarness.Chapter28FiniteVAllIncidentEdgeCone.actual_finite_v_vertex_radial_cone_generated_by_all_edges
#print axioms CannasHarness.Chapter28FiniteVAllIncidentEdgeCone.actual_finite_v_vertex_displacement_edge_combination
#print axioms CannasHarness.Chapter28FiniteVAllIncidentEdgeCone.actualAllIncidentFaceDirections
#print axioms CannasHarness.Chapter28FiniteVAllIncidentEdgeCone.actual_finite_v_vertex_radial_cone_generated_by_all_incident_faces
#print axioms CannasHarness.Chapter28FiniteVAllIncidentEdgeCone.actual_finite_v_vertex_displacement_incident_face_combination
#print axioms CannasHarness.Chapter28FiniteVertexBaseEdges.actualFiniteVertex_height_nonneg
#print axioms CannasHarness.Chapter28FiniteVertexBaseEdges.actualFiniteVertex_normalize_recover
#print axioms CannasHarness.Chapter28FiniteVertexBaseEdges.actualVertexBaseRayFace
#print axioms CannasHarness.Chapter28FiniteVertexBaseEdges.actualVertexBaseRayFace_extreme
#print axioms CannasHarness.Chapter28FiniteVertexBaseEdges.actualVertexBaseRayFace_base
#print axioms CannasHarness.Chapter28FiniteVertexBaseEdges.actualVertexBaseRayFace_hit
#print axioms CannasHarness.Chapter28FiniteVertexBaseEdges.actualVertexBaseRayFace_compact
#print axioms CannasHarness.Chapter28FiniteVertexBaseEdges.actualFiniteVertexBase_extreme_gives_original_edge
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actual_finite_vertex_not_mem_other_hull
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualFiniteVertexSupport
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualFiniteVertexSupport_positive
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualNormalizeVertexDirection
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualFiniteVertexConeBase
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualNormalizeVertexDirection_height
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualFiniteVertexConeBase_convex
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualFiniteVertexConeBase_height
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualFiniteVertexConeBase_compact
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualFiniteVertexConeBase_extreme_subset
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualFiniteVertexConeBase_extreme_finite
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualFiniteVertexConeBase_extreme_hull
#print axioms CannasHarness.Chapter28FiniteVertexConeBase.actualNormalizeVertexDirection_on_base_ray
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualRadialDirections
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualRadialDirections_add
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualRadialDirections_smul
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualConvexRadialCone
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualFiniteVertexDirectionCone
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualFiniteVertexDirectionCone_vertex
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualFiniteVertexDirectionCone_mem
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualFiniteVertexDirectionCone_normalize
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualFiniteVertexDirectionCone_le_radial
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualFiniteVertexDirectionCone_eq_radial
#print axioms CannasHarness.Chapter28FiniteVertexRadialCone.actualFiniteVertexConeBase_radial
#print axioms ActualFiniteVVertexConeRawAudit.short_subsegment_not_actual_edge
#print axioms ActualFiniteVVertexConeRawAudit.singleton_no_actual_edge
