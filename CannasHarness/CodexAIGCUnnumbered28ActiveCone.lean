import CannasHarness.CodexAIGCUnnumbered28NormalBasis
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Cannas §28.1 and §28.3: the local cone of actual facet inequalities

The finite half-space presentation gives the exact local feasible direction
cone at a point. At a vertex the cone is pointed; every positive step along
an actual edge supplies a vector in the cone. This does not assume, or
prove, that all vectors of the cone are nonnegative combinations of the
Delzant edge generators. That edge-ray completeness is needed for the
remaining incidence argument.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Set Filter

namespace CannasHarness.Delzant

variable {d n : ℕ}

/-- The cone cut out by the normals of precisely the inequalities active at p. -/
def ch28ActiveDirectionCone (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {u | ∀ i, dualProjection v p i = bounds i → dualProjection v u i ≤ 0}

private theorem ch28DualProjection_step (v : Fin d → Fin n → ℤ)
    (p u : Fin n → ℝ) (t : ℝ) (i : Fin d) :
    dualProjection v (p + t • u) i = dualProjection v p i + t * dualProjection v u i := by
  simp only [dualProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- All inactive inequalities remain strict simultaneously near p. Thus the
actual half-space polytope is locally defined by its active inequalities. -/
theorem ch28Halfspace_eventually_iff_active (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p : Fin n → ℝ) (hp : p ∈ halfspacePolytope v bounds) :
    ∀ᶠ x in 𝓝 p, x ∈ halfspacePolytope v bounds ↔
      ∀ i, dualProjection v p i = bounds i → dualProjection v x i ≤ bounds i := by
  have hs : ∀ i : Fin d, ∀ᶠ x in 𝓝 p,
      dualProjection v p i ≠ bounds i → dualProjection v x i < bounds i := by
    intro i
    by_cases h : dualProjection v p i = bounds i
    · exact Filter.Eventually.of_forall (fun _ hne ↦ (hne h).elim)
    · have hcont : Continuous (fun x : Fin n → ℝ ↦ dualProjection v x i) := by
        unfold dualProjection
        fun_prop
      have hp_i : dualProjection v p i < bounds i := lt_of_le_of_ne (hp i) h
      exact (hcont.continuousAt.eventually_lt continuousAt_const hp_i).mono
        (fun _ hx _ ↦ hx)
  filter_upwards [Filter.eventually_all.mpr hs] with x hx
  constructor
  · exact fun hx' i _ ↦ hx' i
  · intro hx' i
    by_cases h : dualProjection v p i = bounds i
    · exact hx' i h
    · exact (hx i h).le

/-- Every active-cone vector gives feasible points at all sufficiently small
positive times. Here the index set and constraints are the actual facets. -/
theorem ch28ActiveDirectionCone_eventually_step (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p u : Fin n → ℝ) (hp : p ∈ halfspacePolytope v bounds)
    (hu : u ∈ ch28ActiveDirectionCone v bounds p) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • u ∈ halfspacePolytope v bounds := by
  have hc : Continuous (fun t : ℝ ↦ p + t • u) := by fun_prop
  have hh : Tendsto (fun t : ℝ ↦ p + t • u) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa only [zero_smul, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have H := hh.eventually (ch28Halfspace_eventually_iff_active v bounds p hp)
  filter_upwards [H, self_mem_nhdsWithin] with t ht hpos
  exact ht.mpr fun i hi ↦ by
    rw [ch28DualProjection_step, hi]
    have hu_i := hu i hi
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (mem_Ioi.mp hpos).le hu_i)

/-- The converse holds already from a single positive feasible step. -/
theorem ch28ActiveDirectionCone_of_step (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p u : Fin n → ℝ) (t : ℝ) (ht : 0 < t)
    (hstep : p + t • u ∈ halfspacePolytope v bounds) :
    u ∈ ch28ActiveDirectionCone v bounds p := by
  intro i hi
  have hx := hstep i
  rw [ch28DualProjection_step, hi] at hx
  have H : t * dualProjection v u i ≤ 0 := by linarith
  by_contra! h
  exact (not_lt_of_ge H) (mul_pos ht h)

/-- Equality of the active cone with the set of all actual feasible rays. -/
theorem ch28ActiveDirectionCone_iff_exists_step (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p u : Fin n → ℝ) (hp : p ∈ halfspacePolytope v bounds) :
    u ∈ ch28ActiveDirectionCone v bounds p ↔
      ∃ t : ℝ, 0 < t ∧ p + t • u ∈ halfspacePolytope v bounds := by
  constructor
  · intro hu
    have h := ch28ActiveDirectionCone_eventually_step v bounds p u hp hu
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact (hpos.and h).exists
  · rintro ⟨t,ht,h⟩
    exact ch28ActiveDirectionCone_of_step v bounds p u t ht h

/-- At a vertex, opposite feasible directions must both be zero. -/
theorem ch28ActiveDirectionCone_pointed (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p u : Fin n → ℝ) (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ)
    (hu : u ∈ ch28ActiveDirectionCone v bounds p)
    (hneg : -u ∈ ch28ActiveDirectionCone v bounds p) : u = 0 := by
  have hPlus := ch28ActiveDirectionCone_eventually_step v bounds p u hp.1 hu
  have hMinus := ch28ActiveDirectionCone_eventually_step v bounds p (-u) hp.1 hneg
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ht, hpt, hmt⟩ := (hpos.and (hPlus.and hMinus)).exists
  have hm : p ∈ openSegment ℝ (p + t • u) (p + t • (-u)) := by
    refine ⟨(1 : ℝ)/2, (1 : ℝ)/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have HE := hp.2 hpt hmt hm
  have H : t • u = 0 := by
    apply add_left_cancel (a := p)
    simpa only [add_zero] using HE
  exact (smul_eq_zero.mp H).resolve_left (ne_of_gt ht)

/-- Each of the basis directions supplied by the actual Delzant edge
enumeration belongs to the active cone. No matching is used. -/
theorem ch28ActiveDirectionCone_contains_delzant_edges (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (p : Fin n → ℝ)
    (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) :
    ∃ (_edges : Fin n ≃ {e : Set (Fin n → ℝ) // IsEdge (halfspacePolytope v bounds) e ∧ p ∈ e})
      (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)),
      ∀ i : Fin n, ch28CastVector (b i) ∈ ch28ActiveDirectionCone v bounds p := by
  obtain ⟨edges,b,hb⟩ := hD.2 p hp
  refine ⟨edges,b,fun i ↦ ?_⟩
  obtain ⟨q,t,hq,ht,HE⟩ := hb i
  have hq' := (edges i).property.1.2.1.subset hq
  have H : p + t • ch28CastVector (b i) ∈ halfspacePolytope v bounds := by
    change q = p + t • ch28CastVector (b i) at HE
    exact HE ▸ hq'
  exact ch28ActiveDirectionCone_of_step v bounds p (ch28CastVector (b i)) t ht H

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch28ActiveDirectionCone_iff_exists_step
#print axioms CannasHarness.Delzant.ch28ActiveDirectionCone_pointed
#print axioms CannasHarness.Delzant.ch28ActiveDirectionCone_contains_delzant_edges
