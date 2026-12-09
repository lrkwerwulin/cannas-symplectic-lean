import CannasHarness.NativeDelzantResidualStabilizers

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace CannasHarness.Delzant

variable {n d : ℕ}
variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)

/-- A Delzant facet presentation has a point satisfying all inequalities
strictly: step from a vertex towards the negative dual of its active normal basis. -/
theorem native_exists_strict_delzant_point
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    ∃ x : Fin n → ℝ, ∀ i, dualProjection v x i < bounds i := by
  have hc : IsCompact (halfspacePolytope v bounds) := by
    obtain ⟨s, -, hs⟩ := hD.1
    rw [hs]
    exact s.finite_toSet.isCompact_convexHull ℝ
  have hn : (halfspacePolytope v bounds).Nonempty := by
    obtain ⟨s, hs, he⟩ := hD.1
    rw [he]
    exact (Finset.coe_nonempty.mpr hs).convexHull
  obtain ⟨p, hp⟩ := hc.extremePoints_nonempty hn
  obtain ⟨face, b, hb, hactive⟩ := ch29ActiveFacets_eq_range_of_delzant v bounds hD hF p hp
  let a : Fin n → ℤ := (ch28EdgeEvaluation b).symm (fun _ ↦ -1)
  let w := ch28CastVector a
  have hw (i : Fin n) : dualProjection v w (face i) = -1 := by
    have hA : dualProjection v w (face i) = (ch28EdgeEvaluation b a i : ℝ) := by
      rw [ch28EdgeEvaluation_apply]
      simp only [w, dualProjection, ch28CastVector, hb, Int.cast_sum, Int.cast_mul, mul_comm]
    rw [hA]
    simp [a]
  let x (t : ℝ) := p + t • w
  have hp' : p ∈ halfspacePolytope v bounds := hp.1
  have hline (t : ℝ) (i : Fin d) :
      dualProjection v (x t) i = dualProjection v p i + t * dualProjection v w i := by
    simp only [x, dualProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  have ho : ∀ i : Fin d, ∀ᶠ t : ℝ in 𝓝[>] 0, dualProjection v (x t) i < bounds i := by
    intro i
    by_cases hi : dualProjection v p i = bounds i
    · obtain ⟨j, rfl⟩ := (hactive i).mp hi
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      rw [hline, hi, hw]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht (by norm_num))
    · have hcont : Continuous (fun t : ℝ ↦ dualProjection v p i + t * dualProjection v w i) := by
        fun_prop
      have hlt : dualProjection v p i + (0 : ℝ) * dualProjection v w i < bounds i := by
        simpa using lt_of_le_of_ne (hp' i) hi
      have hh := (hcont.continuousAt.eventually_lt continuousAt_const hlt).filter_mono
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
      exact hh.mono (fun t ht ↦ (hline t i).symm ▸ ht)
  obtain ⟨t, ht⟩ := (Filter.eventually_all.mpr ho).exists
  exact ⟨x t, ht⟩

/-- The actual residual action is effective; it has a point with trivial stabilizer. -/
theorem nativeResidual_effective_of_delzant
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (ht : Function.Surjective (torusProjection v)) :
    ∃ q : ch29KernelOrbitQuotient v bounds, ∀ g,
      ch29ResidualOnClasses v bounds ht g q = q → g = 1 := by
  obtain ⟨x, hx⟩ := native_exists_strict_delzant_point v bounds hD hF
  have hx' : x ∈ halfspacePolytope v bounds := fun i ↦ (hx i).le
  obtain ⟨z, hz, hm⟩ := ch29Exists_zeroLevel_with_moment v bounds x hx'
  exact ⟨Quotient.mk _ ⟨z, hz⟩, fun g hg ↦
    nativeResidual_free_of_strict v bounds ht ⟨z, hz⟩ x hm hx g hg⟩

end CannasHarness.Delzant
