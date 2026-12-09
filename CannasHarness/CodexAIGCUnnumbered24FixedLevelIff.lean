import CannasHarness.CodexAIGCUnnumbered24

/-! Cannas §24.4, printed p. 149, PDF p. 157 b013–b015:
the fixed-covector criterion for preserving a nonempty moment level. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- If the level is nonempty, invariance of the level and coadjoint
fixity of its value are equivalent. For an empty level, the reverse
implication would be vacuous and is not asserted. -/
theorem IsMomentMap.level_preserved_iff_coadjointFixed
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (hm : IsMomentMap ψ w μ)
    {ξ : D →L[ℝ] ℝ} (hne : ∃ p, μ p = ξ) :
    (∀ (g : G) (p : M), μ p = ξ → μ (ψ.action g p) = ξ) ↔
      CoadjointFixed G ξ := by
  constructor
  · intro h g X
    obtain ⟨p, hp⟩ := hne
    have he := hm.equivariant g p X
    rw [hp] at he
    exact he.symm.trans (congrArg (fun η : D →L[ℝ] ℝ ↦ η X) (h g p hp))
  · intro h g p hp
    exact hm.fixedLevel_preserved h g hp

/-- Without nonemptiness, the only additional possibility is an empty level. -/
theorem IsMomentMap.level_preserved_iff_empty_or_coadjointFixed
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (hm : IsMomentMap ψ w μ)
    {ξ : D →L[ℝ] ℝ} :
    (∀ (g : G) (p : M), μ p = ξ → μ (ψ.action g p) = ξ) ↔
      (¬ ∃ p, μ p = ξ) ∨ CoadjointFixed G ξ := by
  classical
  by_cases hne : ∃ p, μ p = ξ
  · rw [hm.level_preserved_iff_coadjointFixed hne]
    simp only [hne, not_true_eq_false, false_or]
  · constructor
    · exact fun _ => Or.inl hne
    · exact fun _ _ p hp => (hne ⟨p, hp⟩).elim

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.IsMomentMap.level_preserved_iff_coadjointFixed
#print axioms CannasHarness.Smooth.IsMomentMap.level_preserved_iff_empty_or_coadjointFixed
