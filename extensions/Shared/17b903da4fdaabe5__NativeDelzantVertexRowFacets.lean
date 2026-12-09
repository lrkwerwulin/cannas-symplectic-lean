import NativeDelzantActualEdgeCoordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Every primitive row constructed from a vertex's true edge coordinate
is an actual nonempty codimension-one extreme face of the finite hull,
rather than just a valid supporting inequality (Cannas Thm. 28.2). -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Set
open scoped BigOperators
namespace NativeDelzantVertexCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def realCoordinate {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (i : Fin n) :
    E →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap

theorem realCoordinate_apply {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (i : Fin n) (x : E) : realCoordinate b i x = b.repr x i := rfl

/-- The equality face for the true supporting row at the vertex. -/
def vertexRowFace {n : ℕ} (s : Set E) (p : E) (b : Module.Basis (Fin n) ℝ E)
    (i : Fin n) : Set E := {x ∈ convexHull ℝ s | b.repr (x-p) i = 0}

private theorem coordinate_of_combo {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (i : Fin n) (p x y : E) (a d : ℝ) (h : a+d=1) :
    b.repr (a • x + d • y - p) i = a * b.repr (x-p) i + d * b.repr (y-p) i := by
  have he : a • x + d • y - p = a • (x-p) + d • (y-p) := by
    rw [smul_sub,smul_sub]
    calc
      _ = (a • x + d • y) - (a • p + d • p) := by rw [← add_smul,h,one_smul]
      _ = _ := by abel
  rw [he]
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]

theorem vertexRowFace_convex {n : ℕ} (s : Set E) (p : E)
    (b : Module.Basis (Fin n) ℝ E) (i : Fin n) : Convex ℝ (vertexRowFace s p b i) := by
  intro x hx y hy a d ha hd had
  exact ⟨convex_convexHull ℝ s hx.1 hy.1 ha hd had,by
    rw [coordinate_of_combo b i p x y a d had,hx.2,hy.2,mul_zero,mul_zero,add_zero]⟩

theorem vertexRowFace_extreme {s : Set E} (hs : s.Finite) (p : E)
    (hp : p ∈ (convexHull ℝ s).extremePoints ℝ) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (hb : HasIncidentEdgeDirections s p b)
    (i : Fin n) : IsExtreme ℝ (convexHull ℝ s) (vertexRowFace s p b i) := by
  refine ⟨fun _ h ↦ h.1,?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a,d,ha,hd,had,he⟩ := hseg
  have hnone := hz.2
  rw [← he,coordinate_of_combo b i p x y a d had] at hnone
  have hx₀ := actualVertexCoordinates_nonneg hs p hp b hb x hx i
  have hy₀ := actualVertexCoordinates_nonneg hs p hp b hb y hy i
  refine ⟨hx,le_antisymm ?_ hx₀⟩
  by_contra! hgt
  have hpos := add_pos_of_pos_of_nonneg (mul_pos ha hgt) (mul_nonneg hd.le hy₀)
  exact hpos.ne' hnone

/-- The equality face spans precisely the kernel of the actual associated
linear row, using genuine positive feasible steps on all other edges. -/
theorem vertexRowFace_vectorSpan_eq_ker {s : Set E} (p : E) (hp : p ∈ convexHull ℝ s)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (i : Fin n)
    (steps : ∀ j, ∃ t : ℝ, 0 < t ∧ p + t • b j ∈ convexHull ℝ s) :
    vectorSpan ℝ (vertexRowFace s p b i) = LinearMap.ker (realCoordinate b i) := by
  let V := vectorSpan ℝ (vertexRowFace s p b i)
  have hpF : p ∈ vertexRowFace s p b i := ⟨hp,by simp⟩
  have hbV (j : Fin n) (hji : j ≠ i) : b j ∈ V := by
    obtain ⟨t,ht,hstep⟩ := steps j
    have hm : p+t • b j ∈ vertexRowFace s p b i := ⟨hstep,by simp [hji]⟩
    have hv := vsub_mem_vectorSpan ℝ hm hpF
    change p+t • b j-p ∈ V at hv
    rw [add_sub_cancel_left] at hv
    have hh := V.smul_mem t⁻¹ hv
    rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at hh
    exact hh
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hpF]
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    exact LinearMap.mem_ker.mpr hq.2
  · intro x hx
    have hxi : b.repr x i = 0 := LinearMap.mem_ker.mp hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro j _
    by_cases h : j=i
    · rw [h,hxi,zero_smul]
      exact V.zero_mem
    · exact V.smul_mem _ (hbV j h)

/-- Actual nonempty facet dimension from surjectivity of the associated
coordinate, not from a supplied rank bound. -/
theorem vertexRowFace_dim {s : Set E} (p : E) (hp : p ∈ convexHull ℝ s)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (i : Fin n)
    (steps : ∀ j, ∃ t : ℝ, 0 < t ∧ p + t • b j ∈ convexHull ℝ s) :
    Module.finrank ℝ (vectorSpan ℝ (vertexRowFace s p b i)) + 1 = n := by
  letI : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have hSur : Function.Surjective (realCoordinate b i) := by
    intro r
    exact ⟨r • b i,by simp [realCoordinate_apply,smul_eq_mul]⟩
  have hDim := (realCoordinate b i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSur,finrank_top,Module.finrank_self,
    Module.finrank_eq_card_basis b,Fintype.card_fin] at hDim
  rw [vertexRowFace_vectorSpan_eq_ker p hp b i steps]
  exact (Nat.add_comm _ 1).trans hDim

/-- Genuine positive steps along the basis directions imply full affine
dimension of the original hull before any facets are imposed. -/
theorem hull_vectorSpan_eq_top_of_basis_steps {s : Set E} (p : E) (hp : p ∈ convexHull ℝ s)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (steps : ∀ j, ∃ t : ℝ, 0 < t ∧ p + t • b j ∈ convexHull ℝ s) :
    vectorSpan ℝ (convexHull ℝ s) = ⊤ := by
  let V := vectorSpan ℝ (convexHull ℝ s)
  have hbV (j : Fin n) : b j ∈ V := by
    obtain ⟨t,ht,hstep⟩ := steps j
    have hv := vsub_mem_vectorSpan ℝ hstep hp
    have hv' : t • b j ∈ V := by
      simpa only [vsub_eq_sub,add_sub_cancel_left] using hv
    have hh := V.smul_mem t⁻¹ hv'
    rwa [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at hh
  apply eq_top_iff.mpr
  intro x _
  rw [← b.sum_repr x]
  exact Submodule.sum_mem V (fun i _ ↦ V.smul_mem _ (hbV i))

end NativeDelzantVertexCone
