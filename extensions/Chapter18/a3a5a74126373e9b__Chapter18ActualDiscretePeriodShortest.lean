import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Max

/-! For the actual subgroup with its inherited topology, a compact set
meets a closed discrete subgroup in finitely many points. From this
one chooses a shortest nonzero period, without any integer lattice
basis or classification. Local finiteness also detects closedness
and discreteness of a genuine subset. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
noncomputable section
open Set Filter Function Topology Metric
namespace CannasHarness.Smooth.Ch18NativePeriodLattice

variable {V : Type} [NormedAddCommGroup V]

/-- The intersection uses the actual ambient compact set and the
actual discrete subspace topology, not a discrete model of that set. -/
theorem finite_inter_compact_of_closed_discrete {s K : Set V}
    (hs : IsClosed s) [DiscreteTopology s] (hK : IsCompact K) :
    (s ∩ K).Finite := by
  have hc := hs.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hf : ((Subtype.val : s → V) ⁻¹' K).Finite := isCompact_iff_finite.mp hc
  apply (hf.image Subtype.val).subset
  rintro x ⟨hx,hKx⟩
  exact ⟨⟨x,hx⟩,hKx,rfl⟩

/-- Local finiteness in ambient norm balls implies closedness. -/
theorem closed_of_finite_inter_closedBall (s : Set V)
    (hf : ∀ R : ℝ, (s ∩ closedBall (0 : V) R).Finite) : IsClosed s := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let r : ℝ := ‖x‖+1
  let K := s ∩ closedBall (0 : V) r
  have hK : IsClosed K := (hf r).isClosed
  have hxB : x ∈ ball (0 : V) r := by
    rw [mem_ball,dist_zero_right]
    dsimp [r]
    exact lt_add_of_pos_right _ zero_lt_one
  have hxK : x ∈ Kᶜ := fun h => hx h.1
  refine Filter.mem_of_superset ((isOpen_ball.inter hK.isOpen_compl).mem_nhds ⟨hxB,hxK⟩) ?_
  intro y hy hys
  exact hy.2 ⟨hys,ball_subset_closedBall hy.1⟩

/-- Every point is isolated in the inherited topology, by deleting
the other points of one finite compact intersection. -/
theorem discrete_of_finite_inter_closedBall (s : Set V)
    (hf : ∀ R : ℝ, (s ∩ closedBall (0 : V) R).Finite) : DiscreteTopology s := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  let r : ℝ := ‖(x : V)‖+1
  let K := (s ∩ closedBall (0 : V) r) \ ({x.val} : Set V)
  let U := ball (0 : V) r ∩ Kᶜ
  have hK : IsClosed K := ((hf r).subset (sdiff_subset : K ⊆ s ∩ closedBall (0:V) r)).isClosed
  have hxB : x.val ∈ ball (0 : V) r := by
    rw [mem_ball,dist_zero_right]
    dsimp [r]
    exact lt_add_of_pos_right _ zero_lt_one
  have hEq : (Subtype.val : s → V) ⁻¹' U = {x} := by
    ext y
    constructor
    · intro hy
      apply mem_singleton_iff.mpr
      apply Subtype.ext
      have hY : y.val ∈ s ∩ closedBall (0:V) r := ⟨y.property,ball_subset_closedBall hy.1⟩
      by_contra hne
      exact hy.2 ⟨hY,fun h => hne (mem_singleton_iff.mp h)⟩
    · intro hy
      subst y
      exact ⟨hxB,fun h => h.2 (mem_singleton _)⟩
  rw [← hEq]
  exact (isOpen_ball.inter hK.isOpen_compl).preimage continuous_subtype_val

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The compact finite search produces a globally shortest nonzero
point, by comparing all points outside the initial ball as well. -/
theorem exists_shortest_nonzero (Γ : AddSubgroup V) (hΓ : IsClosed (Γ : Set V))
    [DiscreteTopology Γ] (hx : ∃ x : V, x ∈ Γ ∧ x ≠ 0) :
    ∃ γ : V, γ ∈ Γ ∧ γ ≠ 0 ∧ ∀ x : V, x ∈ Γ → x ≠ 0 → ‖γ‖ ≤ ‖x‖ := by
  classical
  obtain ⟨x₀,hxΓ,h₀⟩ := hx
  let K := closedBall (0:V) ‖x₀‖
  let S := ((Γ : Set V) ∩ K) \ ({(0:V)} : Set V)
  have hF : S.Finite := (finite_inter_compact_of_closed_discrete hΓ (isCompact_closedBall (0:V) ‖x₀‖))
    |>.subset (sdiff_subset : S ⊆ (Γ : Set V) ∩ K)
  have hIn : x₀ ∈ S := ⟨⟨hxΓ,by
    change x₀ ∈ closedBall (0:V) ‖x₀‖
    rw [mem_closedBall,dist_zero_right]⟩,fun hz => h₀ (mem_singleton_iff.mp hz)⟩
  have hFin : hF.toFinset.Nonempty := ⟨x₀,hF.mem_toFinset.mpr hIn⟩
  obtain ⟨γ,hg,hmin⟩ := hF.toFinset.exists_min_image (fun x => ‖x‖) hFin
  have hgS := hF.mem_toFinset.mp hg
  refine ⟨γ,hgS.1.1,fun hz => hgS.2 (mem_singleton_iff.mpr hz),?_⟩
  intro x hxΓ hx0
  by_cases h : ‖x‖ ≤ ‖x₀‖
  · have hxK : x ∈ K := by
      change x ∈ closedBall (0:V) ‖x₀‖
      rwa [mem_closedBall,dist_zero_right]
    exact hmin x (hF.mem_toFinset.mpr ⟨⟨hxΓ,hxK⟩,fun hz => hx0 (mem_singleton_iff.mp hz)⟩)
  · exact (hmin x₀ (hF.mem_toFinset.mpr hIn)).trans (le_of_lt (lt_of_not_ge h))

/-- Normalize an actual continuous functional against the chosen
nonzero period, by finite-dimensional duality (not a lattice basis). -/
theorem exists_normalized_functional {γ : V} (hγ : γ ≠ 0) :
    ∃ ℓ : V →L[ℝ] ℝ, ℓ γ = 1 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hγ
  exact ⟨l.toContinuousLinearMap,hl⟩

#print axioms finite_inter_compact_of_closed_discrete
#print axioms closed_of_finite_inter_closedBall
#print axioms discrete_of_finite_inter_closedBall
#print axioms exists_shortest_nonzero
#print axioms exists_normalized_functional
end CannasHarness.Smooth.Ch18NativePeriodLattice
