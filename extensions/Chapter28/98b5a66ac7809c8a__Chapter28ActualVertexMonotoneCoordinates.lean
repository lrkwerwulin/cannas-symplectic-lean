import CannasHarness.Chapter28OriginalMultiSheetRadialSupport
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.Convex.Segment

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Set Function Topology BigOperators
namespace CannasHarness.Chapter28ActualVertexMonotoneCoordinates
open CannasHarness.Chapter28OriginalMultiSheetRadialSupport

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Necessity side of a true inward orthant germ, using the literal
vertex coordinates of the same subset P. -/
def ActualInwardVertexGerm (P : Set E) (v : E) (B : Module.Basis ι ℝ E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ P, q-v ∈ Metric.ball (0 : E) ε →
    ∀ i : ι, 0 ≤ B.repr (q-v) i

/-- Convexity globalizes each actual inward coordinate inequality,
without making a point on a second sheet part of a local chart. -/
theorem actualVertex_inward_coordinates {P : Set E} (hP : Convex ℝ P)
    {p q : E} (hp : p ∈ P) (hq : q ∈ P) (B : Module.Basis ι ℝ E)
    (hG : ActualInwardVertexGerm P p B) (i : ι) : 0 ≤ B.repr (q-p) i := by
  obtain ⟨ε,hε,hLocal⟩ := hG
  obtain ⟨t,ht₀,ht₁,htB⟩ := exists_small_positive_ray_time (q-p) ε hε
  let r := p+t • (q-p)
  have hq' : p+(q-p) ∈ P := by rwa [add_comm p (q-p),sub_add_cancel]
  have hr : r ∈ P := hP.add_smul_mem hp hq' ⟨ht₀.le,ht₁.le⟩
  have hDiff : r-p = t • (q-p) := by
    change p+t • (q-p)-p = t • (q-p)
    rw [add_comm,add_sub_cancel_right]
  have h := hLocal r hr (hDiff.symm ▸ htB) i
  rw [hDiff,map_smul] at h
  change 0 ≤ t * B.repr (q-p) i at h
  exact nonneg_of_mul_nonneg_right h ht₀

/-- An improving direction is detected among the same inward edge
basis vectors: no auxiliary edge or feasible direction is introduced. -/
theorem actualVertex_exists_improving_basis_direction [Fintype ι]
    {P : Set E} (hP : Convex ℝ P) {p q : E} (hp : p ∈ P) (hq : q ∈ P)
    (B : Module.Basis ι ℝ E) (hG : ActualInwardVertexGerm P p B)
    (θ : E →ₗ[ℝ] ℝ) (hθ : θ p < θ q) :
    ∃ i : ι, 0 < θ (B i) := by
  classical
  by_contra! hnone
  have hsum : θ (q-p) = ∑ i, B.repr (q-p) i * θ (B i) := by
    calc
      θ (q-p) = θ (∑ i, B.repr (q-p) i • B i) :=
        congrArg θ (B.sum_repr (q-p)).symm
      _ = _ := by simp [map_sum,map_smul,smul_eq_mul]
  have hnon : θ (q-p) ≤ 0 := by
    rw [hsum]
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (actualVertex_inward_coordinates hP hp hq B hG i) (hnone i)
  rw [map_sub] at hnon
  exact (not_le_of_gt hθ) (sub_nonpos.mp hnon)

/-- A true inward orthant at a vertex canonically supplies a strictly
supporting covector of the entire actual convex range at that vertex. -/
theorem actualVertex_exists_unique_exposing_covector [Fintype ι]
    {P : Set E} (hP : Convex ℝ P) {q : E} (hq : q ∈ P)
    (B : Module.Basis ι ℝ E) (hG : ActualInwardVertexGerm P q B) :
    ∃ θ : E →ₗ[ℝ] ℝ, ∀ p ∈ P, p ≠ q → θ p < θ q := by
  classical
  let θ : E →ₗ[ℝ] ℝ := -(∑ i, B.coord i)
  refine ⟨θ,fun p hp hne => ?_⟩
  have hcoord := actualVertex_inward_coordinates hP hq hp B hG
  have hpos : ∃ i : ι, 0 < B.repr (p-q) i := by
    by_contra! h
    apply hne
    apply sub_eq_zero.mp
    apply B.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply]
    exact le_antisymm (h i) (hcoord i)
  obtain ⟨j,hj⟩ := hpos
  have hsum : 0 < ∑ i, B.repr (p-q) i :=
    Finset.sum_pos' (fun i _ => hcoord i) ⟨j,Finset.mem_univ _,hj⟩
  have hS : θ (p-q) = -(∑ i, B.repr (p-q) i) := by
    simp [θ,LinearMap.sum_apply,Module.Basis.coord_apply]
  rw [map_sub] at hS
  linarith

#print axioms actualVertex_inward_coordinates
#print axioms actualVertex_exists_improving_basis_direction
#print axioms actualVertex_exists_unique_exposing_covector
end CannasHarness.Chapter28ActualVertexMonotoneCoordinates
