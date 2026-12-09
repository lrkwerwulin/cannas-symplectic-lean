import CannasHarness.CodexAIGCUnnumbered28
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Int.Order.Units

/-! §28.1 PDF186:b007 and PDF187:b002: textbook standard unit triangle
and its actual integral supporting normals. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators Matrix
open Set
namespace CannasHarness.Delzant
namespace Ch28UnitTriangle
local notation "V" => Fin 2 → ℝ
def normals : Fin 3 → Fin 2 → ℤ := ![![-1,0],![0,-1],![1,1]]
def bounds : Fin 3 → ℝ := ![0,0,1]
def triangle : Set V := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

theorem halfspace_eq_triangle : halfspacePolytope normals bounds = triangle := by
  ext x
  change (∀ i : Fin 3, dualProjection normals x i ≤ bounds i) ↔ _
  have h0 : dualProjection normals x 0 = -(x 0) := by
    unfold dualProjection normals
    rw [Fin.sum_univ_two]
    norm_num
  have h1 : dualProjection normals x 1 = -(x 1) := by
    unfold dualProjection normals
    rw [Fin.sum_univ_two]
    norm_num
  have h2 : dualProjection normals x 2 = x 0 + x 1 := by
    unfold dualProjection
    rw [Fin.sum_univ_two]
    change x 0 * ((1 : ℤ) : ℝ) + x 1 * ((1 : ℤ) : ℝ) = _
    norm_num
  change _ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1
  constructor
  · intro h
    have ha := h 0
    have hb := h 1
    have hc := h 2
    rw [h0] at ha; rw [h1] at hb; rw [h2] at hc
    change -x 0 ≤ 0 at ha
    change -x 1 ≤ 0 at hb
    exact ⟨by linarith,by linarith,hc⟩
  · intro h i
    fin_cases i
    · change dualProjection normals x 0 ≤ 0
      rw [h0]; linarith [h.1]
    · change dualProjection normals x 1 ≤ 0
      rw [h1]; linarith [h.2.1]
    · change dualProjection normals x 2 ≤ 1
      exact h2.le.trans h.2.2

/-- The printed primitive criterion in its equivalent unit-factor form. -/
def IsPrimitive (v : Fin 2 → ℤ) : Prop :=
  ∀ (k : ℤ) (u : Fin 2 → ℤ), v = k • u → k = 1 ∨ k = -1

private theorem primitive_of_unit_coordinate (v : Fin 2 → ℤ) (j : Fin 2)
    (hj : v j = 1 ∨ v j = -1) : IsPrimitive v := by
  intro k u hu
  have h : v j = k * u j := congrFun hu j
  have hv : IsUnit (v j) := by rcases hj with h1 | h1 <;> rw [h1] <;> simp
  rw [h] at hv
  exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left hv)

theorem normals_primitive (i : Fin 3) : IsPrimitive (normals i) := by
  fin_cases i
  · exact primitive_of_unit_coordinate _ 0 (Or.inr rfl)
  · exact primitive_of_unit_coordinate _ 1 (Or.inr rfl)
  · exact primitive_of_unit_coordinate _ 0 (Or.inl rfl)

def vertex : Fin 3 → V := ![![0,0],![1,0],![0,1]]

private theorem vertex_mem (i : Fin 3) : vertex i ∈ triangle := by
  fin_cases i <;> norm_num [triangle,vertex]

private theorem triangle_convex : Convex ℝ triangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 at hx
  change 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1 at hy
  change 0 ≤ a*x 0 + b*y 0 ∧ 0 ≤ a*x 1 + b*y 1 ∧
    (a*x 0 + b*y 0) + (a*x 1 + b*y 1) ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha,mul_le_mul_of_nonneg_left hy.2.2 hb]

def bary (x : V) : Fin 3 → ℝ := ![1 - x 0 - x 1,x 0,x 1]

private theorem bary_nonneg (x : V) (hx : x ∈ triangle) (i : Fin 3) : 0 ≤ bary x i := by
  change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 at hx
  fin_cases i
  · change 0 ≤ 1-x 0-x 1; linarith [hx.2.2]
  · exact hx.1
  · exact hx.2.1

private theorem bary_sum (x : V) : (∑ i, bary x i) = 1 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  change (1-x 0-x 1)+(x 0+x 1) = 1
  ring

private theorem bary_reconstruct (x : V) : (∑ i, bary x i • vertex i) = x := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  funext j
  fin_cases j
  · change (1-x 0-x 1)*0 + (x 0*1+x 1*0) = x 0
    ring
  · change (1-x 0-x 1)*0 + (x 0*0+x 1*1) = x 1
    ring

/-- The exact displayed halfspaces cut out the finite convex hull of the
three vertices, not merely a possibly unbounded region. -/
theorem halfspace_eq_convexHull_vertices :
    halfspacePolytope normals bounds = convexHull ℝ (range vertex) := by
  rw [halfspace_eq_triangle]
  apply subset_antisymm
  · intro x hx
    rw [← bary_reconstruct x]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => bary_nonneg x hx j) (bary_sum x)
      (fun j _ => subset_convexHull ℝ _ (mem_range_self j))
  · apply convexHull_min _ triangle_convex
    rintro _ ⟨j,hj⟩
    rw [← hj]
    exact vertex_mem j

theorem halfspace_isPolytope : IsPolytope (halfspacePolytope normals bounds) := by
  classical
  refine ⟨Finset.univ.image vertex,⟨vertex 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩,?_⟩
  rw [halfspace_eq_convexHull_vertices]
  congr 1
  ext x
  simp


private theorem bary_affine (x y : V) (a b : ℝ) (hab : a+b=1) (j : Fin 3) :
    bary (a • x + b • y) j = a * bary x j + b * bary y j := by
  fin_cases j
  · change 1-(a*x 0+b*y 0)-(a*x 1+b*y 1) =
      a*(1-x 0-x 1)+b*(1-y 0-y 1)
    linear_combination -hab
  · rfl
  · rfl

private theorem bary_vertex_ne (i j : Fin 3) (h : j ≠ i) :
    bary (vertex i) j = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [bary,vertex]

private theorem bary_vertex_self (i : Fin 3) : bary (vertex i) i = 1 := by
  fin_cases i <;> norm_num [bary,vertex]

private theorem vertex_extreme (i : Fin 3) : vertex i ∈ triangle.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨vertex_mem i,?_⟩
  intro x hx y hy h
  obtain ⟨a,b,ha,hb,hab,hs⟩ := h
  have he : ∀ j ≠ i, bary x j = 0 := by
    intro j hj
    have ht := congrArg (fun w : V => bary w j) hs
    rw [bary_affine x y a b hab j,bary_vertex_ne i j hj] at ht
    exact (mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg
      (mul_nonneg ha.le (bary_nonneg x hx j))
      (mul_nonneg hb.le (bary_nonneg y hy j))).mp ht).1).resolve_left ha.ne'
  have hi : bary x i = 1 := by
    have hsum := bary_sum x
    rw [Finset.sum_eq_single i] at hsum
    · exact hsum
    · intro j _ hj; exact he j hj
    · simp
  have hbary : bary x = bary (vertex i) := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [hi,bary_vertex_self]
    · rw [he j hj,bary_vertex_ne i j hj]
  calc
    x = ∑ j, bary x j • vertex j := (bary_reconstruct x).symm
    _ = ∑ j, bary (vertex i) j • vertex j := by rw [hbary]
    _ = vertex i := bary_reconstruct (vertex i)

/-- Actual extreme points of the textbook halfspace polytope. -/
theorem halfspace_extremePoints :
    (halfspacePolytope normals bounds).extremePoints ℝ = range vertex := by
  apply subset_antisymm
  · rw [halfspace_eq_convexHull_vertices]
    exact extremePoints_convexHull_subset
  · intro x hx
    obtain ⟨i,rfl⟩ := hx
    rw [halfspace_eq_triangle]
    exact vertex_extreme i

/-- At the origin the two incident primitive normals form the actual
negative-coordinate lattice basis, hence fit the native Delzant projection. -/
theorem origin_vertexNormalBasis : Ch28VertexNormalBasis normals bounds := by
  let face : Fin 2 ↪ Fin 3 := Fin.castSuccEmb
  let b := (Pi.basisFun ℤ (Fin 2)).map (LinearEquiv.neg ℤ : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ))
  have hp : vertex 0 ∈ (halfspacePolytope normals bounds).extremePoints ℝ := by
    rw [halfspace_extremePoints]
    exact mem_range_self 0
  refine ⟨vertex 0,hp,face,b,?_,?_⟩
  · intro i
    fin_cases i
    · change (∑ j : Fin 2, (vertex 0) j * (normals 0 j : ℝ)) = 0
      rw [Fin.sum_univ_two]
      norm_num [vertex,normals]
    · change (∑ j : Fin 2, (vertex 0) j * (normals 1 j : ℝ)) = 0
      rw [Fin.sum_univ_two]
      norm_num [vertex,normals]
  · intro i
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [b,face,normals,Pi.basisFun_apply,Pi.single_apply]

theorem unitTriangle_lattice_and_real_projection_surjective :
    Function.Surjective (ch28LatticeProjection normals) ∧
      Function.Surjective (ch28RealProjection normals) :=
  ch28Projection_surjective_of_vertex normals bounds origin_vertexNormalBasis


/-- Literal textbook no-factor-with-absolute-value-bigger-than-one
criterion, including the zero-vector edge case. -/
theorem isPrimitive_iff_printed (v : Fin 2 → ℤ) :
    IsPrimitive v ↔ ∀ (k : ℤ) (u : Fin 2 → ℤ), v = k • u → ¬ 1 < |k| := by
  constructor
  · intro h k u hu
    rcases h k u hu with rfl | rfl <;> norm_num
  · intro h k u hu
    have hk0 : k ≠ 0 := by
      intro hz
      subst k
      rw [zero_smul] at hu
      have hh := h 2 0 (by rw [hu,smul_zero])
      norm_num at hh
    have hp := abs_pos.mpr hk0
    have hle := le_of_not_gt (h k u hu)
    have ha : |k| = 1 := by omega
    exact Int.isUnit_iff.mp (Int.isUnit_iff_abs_eq.mpr ha)

theorem printed_primitive_examples :
    IsPrimitive ![1,1] ∧ IsPrimitive ![4,3] ∧ IsPrimitive ![1,0] ∧
      ¬IsPrimitive ![2,2] ∧ ¬IsPrimitive ![3,6] := by
  refine ⟨primitive_of_unit_coordinate _ 0 (Or.inl rfl), ?_,
    primitive_of_unit_coordinate _ 0 (Or.inl rfl),?_,?_⟩
  · intro k u hu
    have h0 := congrFun hu (0 : Fin 2)
    have h1 := congrFun hu (1 : Fin 2)
    change 4 = k * u 0 at h0
    change 3 = k * u 1 at h1
    have h : (1 : ℤ) = k*(u 0-u 1) := by linear_combination h0-h1
    have he : IsUnit (k*(u 0-u 1)) := by rw [← h]; simp
    exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left he)
  · intro h
    have he := h 2 ![1,1] (by funext j; fin_cases j <;> decide)
    norm_num at he
  · intro h
    have he := h 3 ![1,2] (by funext j; fin_cases j <;> decide)
    norm_num at he

#print axioms isPrimitive_iff_printed
#print axioms printed_primitive_examples
#print axioms halfspace_eq_triangle
#print axioms normals_primitive
#print axioms halfspace_eq_convexHull_vertices
#print axioms halfspace_isPolytope
#print axioms halfspace_extremePoints
#print axioms origin_vertexNormalBasis
#print axioms unitTriangle_lattice_and_real_projection_surjective
end Ch28UnitTriangle
end CannasHarness.Delzant
