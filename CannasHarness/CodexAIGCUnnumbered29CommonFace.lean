import CannasHarness.CodexAIGCUnnumbered29Stabilizers

/-! §29.3: a vertex retaining the active facets of a point of the polytope. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

open Set
namespace CannasHarness.Delzant
variable {n d : ℕ}

/-- The intersection of all the facet hyperplanes active at x with the
actual half-space polytope. -/
def ch29CommonActiveFace (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | y ∈ halfspacePolytope v bounds ∧
    ∀ i, dualProjection v x i = bounds i → dualProjection v y i = bounds i}

private theorem ch29Row_continuous (v : Fin d → Fin n → ℤ) (i : Fin d) :
    Continuous (fun y : Fin n → ℝ ↦ dualProjection v y i) := by
  unfold dualProjection
  exact continuous_finset_sum _ fun j _ ↦ (continuous_apply j).mul continuous_const

/-- The common active face is extreme: equality in a strict
convex combination of two feasible points forces both equalities. -/
theorem ch29CommonActiveFace_isExtreme (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : Fin n → ℝ) :
    IsExtreme ℝ (halfspacePolytope v bounds) (ch29CommonActiveFace v bounds x) := by
  refine ⟨fun _ h ↦ h.1, ?_⟩
  intro u hu w hw q hq hs
  refine ⟨hu, fun i hi ↦ ?_⟩
  obtain ⟨a,b,ha,hb,hab,he⟩ := hs
  have hq' := hq.2 i hi
  rw [← he] at hq'
  have hr : dualProjection v (a • u + b • w) i =
      a * dualProjection v u i + b * dualProjection v w i := by
    simp only [dualProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hr] at hq'
  refine le_antisymm (hu i) ?_
  by_contra! hh
  have hsum := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hh ha)
    (mul_le_mul_of_nonneg_left (hw i) hb.le)
  rw [← add_mul, hab, one_mul, hq'] at hsum
  exact (lt_irrefl _) hsum

/-- Any point of the actual finite polytope has a vertex at which all of
its active inequalities remain active. No simplicity is needed. -/
theorem ch29Exists_vertex_with_active_superset
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (x : Fin n → ℝ)
    (hP : IsPolytope (halfspacePolytope v bounds))
    (hx : x ∈ halfspacePolytope v bounds) :
    ∃ p ∈ (halfspacePolytope v bounds).extremePoints ℝ,
      ∀ i, dualProjection v x i = bounds i → dualProjection v p i = bounds i := by
  have hK : IsCompact (halfspacePolytope v bounds) := by
    obtain ⟨s, -, hs⟩ := hP
    rw [hs]
    exact s.finite_toSet.isCompact_convexHull ℝ
  let S := {y : Fin n → ℝ | ∀ i,
    dualProjection v x i = bounds i → dualProjection v y i = bounds i}
  have eS : S = ⋂ i, ⋂ (_ : dualProjection v x i = bounds i),
      {y : Fin n → ℝ | dualProjection v y i = bounds i} := by
    ext y
    simp [S]
  have hS : IsClosed S := by
    rw [eS]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (ch29Row_continuous v i) continuous_const
  have hF : IsCompact (ch29CommonActiveFace v bounds x) :=
    hK.inter_right hS
  have hxF : x ∈ ch29CommonActiveFace v bounds x := ⟨hx, fun _ h ↦ h⟩
  obtain ⟨p,hp⟩ := hF.extremePoints_nonempty ⟨x,hxF⟩
  exact ⟨p, (ch29CommonActiveFace_isExtreme v bounds x).extremePoints_subset_extremePoints hp,
    hp.1.2⟩

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29Exists_vertex_with_active_superset
