import CannasHarness.Chapter28RealEdgeBasisOrthantGerm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Topology Module
namespace CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
open CannasHarness.Chapter28RealEdgeBasisSupports
open CannasHarness.Chapter28RealEdgeBasisOrthantGerm
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  (vertices : Set V) (hV : vertices.Finite)
local notation "P" => convexHull ℝ vertices

/-- The TRUE original vertices,not a supplied facet enumeration. -/
abbrev ActualFiniteVVertex := (convexHull ℝ vertices).extremePoints ℝ

/-- Actual finite index for the finite real H-presentation. -/
abbrev ActualFiniteVNormalIndex (n : ℕ) := (ActualFiniteVVertex vertices)×Fin n

include hV in
@[reducible] def actualFiniteVNormalIndexFintype : Fintype (ActualFiniteVNormalIndex vertices n) := by
  have hF : ((convexHull ℝ vertices).extremePoints ℝ).Finite := hV.subset extremePoints_convexHull_subset
  letI := hF.fintype
  infer_instance

include hV in
/-- Every continuous real functional genuinely has an ACTUAL extreme
maximizer on the original nonempty finite-V polytope. Not an input. -/
theorem actualFiniteV_extreme_maximizer (hP : (P).Nonempty) (f : V→L[ℝ]ℝ) :
    ∃p : V,p∈(P).extremePoints ℝ∧∀x∈P,f x≤f p := by
  have hCompact : IsCompact P := hV.isCompact_convexHull ℝ
  have hF : ((P).extremePoints ℝ).Finite := hV.subset extremePoints_convexHull_subset
  have hHull : convexHull ℝ ((P).extremePoints ℝ)=P := by
    rw [←(hF.isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints hCompact (convex_convexHull ℝ vertices)
  obtain ⟨p,hp,hMax⟩ := hF.isCompact.exists_isMaxOn (hCompact.extremePoints_nonempty hP)
    f.continuous.continuousOn
  refine ⟨p,hp,?_⟩
  have hSub : (P).extremePoints ℝ⊆{x : V | f x≤f p} := fun x hx↦hMax hx
  have hConv : Convex ℝ {x : V | f x≤f p} := convex_halfSpace_le f.toLinearMap.isLinear (f p)
  intro x hx
  rw [←hHull] at hx
  exact convexHull_min hSub hConv hx

variable (R : (p : ActualFiniteVVertex vertices)→Basis (Fin n) ℝ V)
  (length : ActualFiniteVVertex vertices→Fin n→ℝ)

/-- Literal REAL outward support normal at a true vertex:negative
full edge coordinates. Integrality/primitivity is a SEPARATE stage. -/
def actualFiniteVRealNormal (j : ActualFiniteVNormalIndex vertices n) : V→L[ℝ]ℝ :=
  -((ContinuousLinearMap.proj j.2).comp (actualRealEdgeCoordinates (R j.1)).toContinuousLinearMap)

def actualFiniteVRealBound (j : ActualFiniteVNormalIndex vertices n) : ℝ :=
  actualFiniteVRealNormal vertices R j j.1.val

/-- Honest literal normal evaluation,with the sign fixed explicitly. -/
theorem actualFiniteVRealNormal_value (j : ActualFiniteVNormalIndex vertices n) (x : V) :
    actualFiniteVRealNormal vertices R j x= -actualRealEdgeCoordinates (R j.1) x j.2 := rfl

/-- Exact affine inequality vs inward edge coordinates,no relabeling. -/
theorem actualFiniteVRealNormal_inequality (j : ActualFiniteVNormalIndex vertices n) (x : V) :
    actualFiniteVRealNormal vertices R j x≤actualFiniteVRealBound vertices R j↔
      0≤actualRealEdgeCoordinates (R j.1) (x-j.1.val) j.2 := by
  rw [actualFiniteVRealNormal_value]
  change -actualRealEdgeCoordinates (R j.1) x j.2≤
    -actualRealEdgeCoordinates (R j.1) j.1.val j.2↔_
  rw [map_sub,Pi.sub_apply]
  constructor <;> intro h <;> linarith

variable (hLength : ∀p i,0<length p i)
  (hEdges : ∀p : ActualFiniteVVertex vertices,
    HasActualCompleteRealEdgeBasis vertices p.val (R p) (length p))

include hV hLength hEdges in
/-- TRUE finite real H-carrier FROM finite-V plus complete REAL edge
bases at actual vertices. Neither an H-presentation nor a local germ
is supplied. The exact integer-normal bridge remains separate. -/
theorem actualFiniteVRealHalfspace_carrier (hP : (P).Nonempty) :
    P={x : V | ∀j : ActualFiniteVNormalIndex vertices n,
      actualFiniteVRealNormal vertices R j x≤actualFiniteVRealBound vertices R j} := by
  ext x
  constructor
  · intro hx j
    rw [actualFiniteVRealNormal_inequality]
    exact actualCompleteRealEdge_global_supports vertices hV j.1.val j.1.property
      (R j.1) (length j.1) (hLength j.1) (hEdges j.1) x hx j.2
  · intro hx
    by_contra hNot
    obtain ⟨f,c,hAll,hX⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ vertices) (hV.isClosed_convexHull ℝ) hNot
    obtain ⟨p,hp,hMax⟩ := actualFiniteV_extreme_maximizer vertices hV hP f
    let q : ActualFiniteVVertex vertices := ⟨p,hp⟩
    have hCoords (i : Fin n) : 0≤actualRealEdgeCoordinates (R q) (x-p) i :=
      (actualFiniteVRealNormal_inequality vertices R (q,i) x).mp (hx (q,i))
    have hSlope (i : Fin n) : f (R q i)≤0 := by
      have he := actualCompleteRealEdge_endpoint vertices p (R q) (length q) (hEdges q) i
      have h := hMax (p+length q i•R q i) he
      rw [map_add,map_smul,smul_eq_mul] at h
      by_contra hn
      have hPos : 0<length q i*f (R q i) := mul_pos (hLength q i) (lt_of_not_ge hn)
      linarith
    have hEval : f (x-p)=∑i : Fin n,actualRealEdgeCoordinates (R q) (x-p) i*f (R q i) := by
      conv_lhs => rw [←actualRealEdgeCoordinates_expansion (R q) (x-p)]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      rfl
    have hNonpos : (∑i : Fin n,actualRealEdgeCoordinates (R q) (x-p) i*f (R q i))≤0 :=
      Finset.sum_nonpos (fun i _↦mul_nonpos_of_nonneg_of_nonpos (hCoords i) (hSlope i))
    rw [←hEval,map_sub] at hNonpos
    have hPsep := hAll p hp.1
    linarith

end CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
