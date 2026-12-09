import NativeDelzantVertexExtremeRay
import NativeDelzantVertexHalfspaces
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Every genuine finite-hull direction at a Delzant vertex is a
nonnegative combination of the actual incident edge-basis rays.
Combined with strict separation, this gives the complete original
polytope as the intersection of the actual vertex coordinate halfspaces. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set
namespace NativeDelzantVertexCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact incidence information supplied by the book's edge bijection:
each actual incident extreme 1-face contains a strictly positive step
along one of the chosen basis directions. -/
def HasIncidentEdgeDirections {n : ℕ} (s : Set E) (p : E)
    (b : Module.Basis (Fin n) ℝ E) : Prop :=
  ∀ F : Set E, Convex ℝ F → IsExtreme ℝ (convexHull ℝ s) F →
    Module.finrank ℝ (vectorSpan ℝ F) = 1 → p ∈ F →
    ∃ (i : Fin n) (t : ℝ), 0 < t ∧ p + t • b i ∈ F

private theorem normalizedExtreme_is_edge_basis_ray
    {s : Set E} {p : E} (hp : p ∈ convexHull ℝ s) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (hb : HasIncidentEdgeDirections s p b)
    (L : E →L[ℝ] ℝ) (hL : ∀ z ∈ s \ {p}, 0 < L (z-p)) {u : E}
    (hu : u ∈ (normalizedSection s p L).extremePoints ℝ) :
    ∃ (i : Fin n) (c : ℝ), 0 < c ∧ u = c • b i := by
  have hU := height_one_on_section s p L hL u hu.1
  have hun : u ≠ 0 := by
    intro h
    simp [h] at hU
  have hd : Module.finrank ℝ (vectorSpan ℝ (rayCut s p u)) = 1 := by
    rw [rayCut_vectorSpan_eq hp L hL hu,finrank_span_singleton hun]
  have hpF : p ∈ rayCut s p u := ⟨hp,0,le_rfl,by simp⟩
  obtain ⟨i,t,ht,hq⟩ := hb (rayCut s p u) (convex_rayCut s p u)
    (isExtreme_rayCut s p L hL hu) hd hpF
  obtain ⟨r,hr,he⟩ := hq.2
  have he' : t • b i = r • u := by simpa using he
  have hr' : 0 < r := by
    by_contra! hh
    have h0 : r = 0 := le_antisymm hh hr
    have ht0 : t • b i = 0 := by simpa [h0] using he'
    exact (smul_eq_zero.mp ht0).elim ht.ne' (b.ne_zero i)
  refine ⟨i,r⁻¹*t,mul_pos (inv_pos.mpr hr') ht,?_⟩
  have h := congrArg (fun w : E ↦ r⁻¹ • w) he'
  simpa [smul_smul,hr'.ne'] using h.symm

/-- All points of the original finite convex hull satisfy all the
nonnegative basis-coordinate inequalities at this actual vertex. -/
theorem actualVertexCoordinates_nonneg {s : Set E} (hs : s.Finite)
    (p : E) (hp : p ∈ (convexHull ℝ s).extremePoints ℝ) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (hb : HasIncidentEdgeDirections s p b)
    (q : E) (hq : q ∈ convexHull ℝ s) :
    ∀ i, 0 ≤ b.repr (q-p) i := by
  by_cases h : q = p
  · simp [h]
  obtain ⟨L,hL⟩ := exists_vertexHeight hs p hp
  obtain ⟨hpos,hNorm⟩ := normalize_nonzero_vertex_direction s p L hL q hq h
  let C := {x : E | ∀ i, 0 ≤ b.repr x i}
  have hc : Convex ℝ C := by
    intro x hx y hy a d ha hd _ i
    simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hd (hy i))
  have hExt : (normalizedSection s p L).extremePoints ℝ ⊆ C := by
    intro u hu
    obtain ⟨i,c,hc',rfl⟩ :=
      normalizedExtreme_is_edge_basis_ray hp.1 b hb L hL hu
    intro j
    by_cases hij : i = j
    · simpa [hij] using hc'.le
    · simp [hij]
  have hsub : normalizedSection s p L ⊆ C := by
    rw [← normalizedSection_eq_convexHull_extremePoints hs p L]
    exact convexHull_min hExt hc
  have hn := hsub hNorm
  have he : q-p = L (q-p) • ((L (q-p))⁻¹ • (q-p)) := by
    rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
  rw [he]
  intro i
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul]
  have hi : 0 ≤ (L (q-p))⁻¹ * b.repr (q-p) i := by
    simpa only [map_smul,Finsupp.smul_apply,smul_eq_mul] using hn i
  exact mul_nonneg hpos.le hi

/-- The full original finite convex hull is the intersection of the
dual halfspaces of its specified genuine incident-edge bases. -/
theorem actualHull_eq_vertexHalfspaces {s : Set E} (hs : s.Finite) (hne : s.Nonempty)
    {n : ℕ} (b : VertexBasis s n)
    (incidence : ∀ p, HasIncidentEdgeDirections s p.1 (b p))
    (step : ∀ p i, ∃ t : ℝ, 0 < t ∧ p.1 + t • b p i ∈ convexHull ℝ s) :
    allVertexHalfspaces b = convexHull ℝ s :=
  allVertexHalfspaces_eq_hull hs hne b step fun q hq p ↦
    actualVertexCoordinates_nonneg hs p.1 p.property (b p) (incidence p) q hq

end NativeDelzantVertexCone
