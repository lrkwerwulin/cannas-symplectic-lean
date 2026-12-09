import CannasHarness.CodexAIGCChapter28TrapezoidFaces

/-! §28.1 PDF186:b001: for the drawn family, the edge-based native
Delzant property is equivalent to an integer horizontal-run/height. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators Matrix
open Set
namespace CannasHarness.Delzant.Ch28Trapezoid
local notation "V" => Fin 2 → ℝ
local notation "Z" => Fin 2 → ℤ

def incidentFaceIndex (k : Fin 4) : Fin 2 → Fin 4 := ![![0,3],![0,1],![2,1],![2,3]] k

private theorem incidentFaceIndex_injective (k : Fin 4) : Function.Injective (incidentFaceIndex k) := by
  intro i j h
  fin_cases k <;> fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem incident_iff (k f : Fin 4) :
    f ∈ range (incidentFaceIndex k) ↔ k = firstCorner f ∨ k = secondCorner f := by
  fin_cases k <;> fin_cases f <;> simp [incidentFaceIndex,firstCorner,secondCorner]

def trapezoidIncidentEdges (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) (k : Fin 4) :
    Fin 2 ≃ {e : Set V // IsEdge (region s w h) e ∧ trapezoidVertices s w h k ∈ e} :=
  Equiv.ofBijective (fun i =>
      ⟨boundaryFace s w h (incidentFaceIndex k i),boundaryFace_isEdge s w h hs hw hh _,
        (corner_mem_boundary_iff s w h hs hw hh k _).mpr
          ((incident_iff k _).mp (mem_range_self i))⟩) (by
    constructor
    · intro i j h'
      exact incidentFaceIndex_injective k (boundaryFace_injective s w h hs hw hh (congrArg Subtype.val h'))
    · rintro ⟨e,he,hk⟩
      obtain ⟨f,rfl⟩ := (isEdge_iff_boundaryFace s w h hs hw hh e).mp he
      obtain ⟨i,rfl⟩ := (incident_iff k f).mpr ((corner_mem_boundary_iff s w h hs hw hh k f).mp hk)
      exact ⟨i,Subtype.ext rfl⟩)

private def lowerRightBasis (p : ℤ) : Z ≃ₗ[ℤ] Z where
  toFun x := ![-x 0-p*x 1,x 1]
  invFun x := ![-x 0-p*x 1,x 1]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by
    ext j; fin_cases j
    · simp; ring
    · rfl
  map_smul' a x := by
    ext j; fin_cases j
    · simp; ring
    · rfl

private def upperRightBasis (p : ℤ) : Z ≃ₗ[ℤ] Z where
  toFun x := ![-x 0+p*x 1,-x 1]
  invFun x := ![-x 0-p*x 1,-x 1]
  left_inv x := by
    ext j; fin_cases j
    · simp
    · simp
  right_inv x := by
    ext j; fin_cases j
    · simp
    · simp
  map_add' x y := by
    ext j; fin_cases j
    · simp; ring
    · simp [add_comm]
  map_smul' a x := by
    ext j; fin_cases j
    · simp; ring
    · simp

private def upperLeftBasis : Z ≃ₗ[ℤ] Z where
  toFun x := ![x 0,-x 1]
  invFun x := ![x 0,-x 1]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> simp [add_comm]
  map_smul' a x := by ext j; fin_cases j <;> simp

def trapezoidInwardBasis (p : ℤ) (k : Fin 4) : Module.Basis (Fin 2) ℤ Z :=
  (Pi.basisFun ℤ _).map (![LinearEquiv.refl ℤ Z, lowerRightBasis p,
    upperRightBasis p,upperLeftBasis] k)

def otherTrapezoidEndpoint (k : Fin 4) : Fin 2 → Fin 4 := ![![1,3],![0,2],![3,1],![2,0]] k
def edgeLength (s w h : ℝ) (k : Fin 4) : Fin 2 → ℝ := ![![w+s*h,h],![w+s*h,h],![w,h],![w,h]] k

theorem edgeLength_pos (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) (k : Fin 4) (i : Fin 2) :
    0 < edgeLength s w h k i := by
  have hW := add_pos_of_pos_of_nonneg hw (mul_nonneg hs hh.le)
  fin_cases k <;> fin_cases i <;> first | exact hW | exact hh | exact hw

theorem otherEndpoint_mem_trapezoidIncidentEdges (s w h : ℝ)
    (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) (k : Fin 4) (i : Fin 2) :
    trapezoidVertices s w h (otherTrapezoidEndpoint k i) ∈
      (trapezoidIncidentEdges s w h hs hw hh k i).1 := by
  change _ ∈ boundaryFace s w h (incidentFaceIndex k i)
  rw [corner_mem_boundary_iff s w h hs hw hh]
  fin_cases k <;> fin_cases i <;> decide

theorem otherEndpoint_eq_add_smul (p : ℤ) (w h : ℝ) (k : Fin 4) (i : Fin 2) :
    trapezoidVertices (p:ℝ) w h (otherTrapezoidEndpoint k i) =
      trapezoidVertices (p:ℝ) w h k + edgeLength (p:ℝ) w h k i •
        (fun j => (trapezoidInwardBasis p k i j : ℝ)) := by
  funext j
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals norm_num [trapezoidVertices,otherTrapezoidEndpoint,trapezoidInwardBasis,lowerRightBasis,
    upperRightBasis,upperLeftBasis,edgeLength,lowerCorner,upperCorner,leftTop,Pi.basisFun_apply,
    Pi.single_apply,Pi.add_apply,Pi.smul_apply]
  all_goals first | rfl | ring_nf
  all_goals rfl

theorem isDelzant_of_integer_slope (p : ℤ) (hp : 0 ≤ p) (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    IsDelzant (region (p:ℝ) w h) := by
  have hp' : (0:ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨trapezoid_isPolytope _ w h hp' hw hh,?_⟩
  intro x hx
  rw [extremePoints_eq_trapezoidVertices _ w h hp' hw hh] at hx
  obtain ⟨k,rfl⟩ := hx
  exact ⟨trapezoidIncidentEdges _ w h hp' hw hh k,trapezoidInwardBasis p k,
    fun i => ⟨_,_,otherEndpoint_mem_trapezoidIncidentEdges _ w h hp' hw hh k i,
      edgeLength_pos _ w h hp' hw hh k i,otherEndpoint_eq_add_smul p w h k i⟩⟩

theorem trapezoid_isDelzant_iff_integer_slope (s w h : ℝ)
    (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    IsDelzant (region s w h) ↔ ∃ p : ℤ, s = p ∧ 0 ≤ p := by
  constructor
  · exact slope_integer_of_isDelzant s w h hs hw hh
  · rintro ⟨p,rfl,hp⟩
    exact isDelzant_of_integer_slope p hp w h hw hh

theorem rational_trapezoid_isDelzant_iff (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q)
    (hg : p.gcd q = 1) (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    IsDelzant (halfspacePolytope (normals p q) (bounds p q w h)) ↔ q = 1 := by
  constructor
  · intro hd
    by_contra hn
    exact not_delzant_rational_trapezoid p q hp (by omega) hg w h hw hh hd
  · rintro rfl
    rw [halfspace_eq_region p 1 (by decide),Int.cast_one,div_one]
    exact isDelzant_of_integer_slope p hp w h hw hh

#print axioms isDelzant_of_integer_slope
#print axioms trapezoid_isDelzant_iff_integer_slope
#print axioms rational_trapezoid_isDelzant_iff
end CannasHarness.Delzant.Ch28Trapezoid
