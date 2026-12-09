import NativeDelzantActualEdgeCoordinates
import NativeDelzantPrimitiveCornerRows

/-! From the book's genuine incident integral edge data, construct the
finite family of supporting primitive rows and prove exact equality of its
halfspace intersection with the original finite convex hull (Thm. 28.2).
The family may repeat a row; exact nonempty-facet dedup is a separate step. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set
open scoped BigOperators
namespace NativeDelzantVertexCone

variable {n : ℕ}

/-- All actual incident 1-faces at the given vertex of the finite hull. -/
abbrev IncidentEdge (s : Set (Fin n → ℝ)) (p : Fin n → ℝ) :=
  {F : Set (Fin n → ℝ) //
    Convex ℝ F ∧ IsExtreme ℝ (convexHull ℝ s) F ∧
    Module.finrank ℝ (vectorSpan ℝ F) = 1 ∧ p ∈ F}

/-- The book's chosen literal incident-edge basis and edge enumeration at
each original vertex, before any defining inequalities are known. -/
structure ActualIntegralEdgeData (s : Set (Fin n → ℝ)) where
  basis : ∀ _ : ((convexHull ℝ s).extremePoints ℝ), Module.Basis (Fin n) ℤ (Fin n → ℤ)
  edge : ∀ p : ((convexHull ℝ s).extremePoints ℝ), Fin n ≃ IncidentEdge s p.1
  step : ∀ p i, ∃ t : ℝ, 0 < t ∧
    p.1 + t • (fun j ↦ (basis p i j : ℝ)) ∈ (edge p i).1

theorem actualIntegralEdge_incidence {s : Set (Fin n → ℝ)} (R : ActualIntegralEdgeData s)
    (p : ((convexHull ℝ s).extremePoints ℝ)) :
    HasIncidentEdgeDirections s p.1 (realBasis (R.basis p)) := by
  intro F hConv hExt hdim hP
  let f : IncidentEdge s p.1 := ⟨F,hConv,hExt,hdim,hP⟩
  let i := (R.edge p).symm f
  obtain ⟨t,ht,hstep⟩ := R.step p i
  have hF : (R.edge p i).1 = F :=
    congrArg Subtype.val ((R.edge p).apply_symm_apply f)
  refine ⟨i,t,ht,?_⟩
  rw [realBasis_apply]
  exact hF ▸ hstep

theorem actualIntegralEdge_step_hull {s : Set (Fin n → ℝ)} (R : ActualIntegralEdgeData s)
    (p : ((convexHull ℝ s).extremePoints ℝ)) (i : Fin n) :
    ∃ t : ℝ, 0 < t ∧ p.1 + t • realBasis (R.basis p) i ∈ convexHull ℝ s := by
  obtain ⟨t,ht,hstep⟩ := R.step p i
  exact ⟨t,ht,by
    rw [realBasis_apply]
    exact (R.edge p i).property.2.1.subset hstep⟩

abbrev IntegralRowIndex (s : Set (Fin n → ℝ)) :=
  ((convexHull ℝ s).extremePoints ℝ) × Fin n

def actualOutwardRow {s : Set (Fin n → ℝ)} (R : ActualIntegralEdgeData s)
    (k : IntegralRowIndex s) : Fin n → ℤ := -integralDualRow (R.basis k.1) k.2

def actualRowValue {s : Set (Fin n → ℝ)} (R : ActualIntegralEdgeData s)
    (k : IntegralRowIndex s) (x : Fin n → ℝ) : ℝ :=
  ∑ j, x j * (actualOutwardRow R k j : ℝ)

def actualRowBound {s : Set (Fin n → ℝ)} (R : ActualIntegralEdgeData s)
    (k : IntegralRowIndex s) : ℝ := actualRowValue R k k.1.1

/-- The indexed actual row family, before removing repeated facets. -/
theorem intersection_actualRows_eq_hull {s : Set (Fin n → ℝ)} (hs : s.Finite)
    (hne : s.Nonempty) (R : ActualIntegralEdgeData s) :
    {x | ∀ k, actualRowValue R k x ≤ actualRowBound R k} = convexHull ℝ s := by
  rw [← actualHull_eq_vertexHalfspaces hs hne (fun p ↦ realBasis (R.basis p))
    (actualIntegralEdge_incidence R) (actualIntegralEdge_step_hull R)]
  ext x
  constructor
  · intro hx p i
    exact (corner_halfspace_eq_negative_dual (R.basis p) p.1 x i).2 (hx (p,i))
  · intro hx k
    exact (corner_halfspace_eq_negative_dual (R.basis k.1) k.1.1 x k.2).1 (hx k.1 k.2)

/-- Every original Delzant convex hull with the actual incident integral
basis data has a finite primitive halfspace presentation with exact
inequality signs and supporting constants. Each row is attached to
one actual vertex and one index of its chosen integral basis. -/
theorem finitePrimitiveRows_of_actual_edges
    (s : Set (Fin n → ℝ)) (hs : s.Finite) (hne : s.Nonempty)
    (R : ActualIntegralEdgeData s) :
    ∃ (d : ℕ) (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ),
      (∀ i (k : ℤ), (∃ w : Fin n → ℤ, v i = k • w) → k = 1 ∨ k = -1) ∧
      {x : Fin n → ℝ | ∀ i, (∑ j, x j * (v i j : ℝ)) ≤ bounds i} = convexHull ℝ s := by
  let S := (convexHull ℝ s).extremePoints ℝ
  have hS : S.Finite := hs.subset extremePoints_convexHull_subset
  letI : Fintype S := hS.fintype
  let d := Fintype.card (S × Fin n)
  let e : Fin d ≃ S × Fin n := (Fintype.equivFin _).symm
  let v (i : Fin d) : Fin n → ℤ := actualOutwardRow R (e i)
  let bounds (i : Fin d) : ℝ := actualRowBound R (e i)
  refine ⟨d,v,bounds,?_,?_⟩
  · intro i
    exact negative_integralDualRow_primitive (R.basis (e i).1) (e i).2
  · rw [← intersection_actualRows_eq_hull hs hne R]
    ext q
    constructor
    · intro h k
      let j := e.symm k
      have hj : e j = k := e.apply_symm_apply k
      have hjh := h j
      simpa [v,bounds,actualRowValue,hj] using hjh
    · intro h j
      exact h (e j)

end NativeDelzantVertexCone
