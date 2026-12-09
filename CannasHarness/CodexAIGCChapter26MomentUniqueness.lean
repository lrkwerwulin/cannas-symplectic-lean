import CannasHarness.CodexAIGCChapter26ComomentForward

/-! §26.4 PDF175:b008–009, Theorem 26.5: uniqueness of actual
moment maps if the first real Lie algebra cohomology vanishes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26MomentUniqueness

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The difference of the two actual moment covectors at each point
annihilates the commutator. This does not require connectedness of the base. -/
theorem momentDifference_annihilates_bracket
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ₁ μ₂ : M → D →L[ℝ] ℝ} (h₁ : IsMomentMap ψ w μ₁) (h₂ : IsMomentMap ψ w μ₂)
    (p : M) (X Y : D) :
    (μ₁ p - μ₂ p) (lieBracketAtUnit (G := G) X Y) = 0 := by
  have eq₁ := congrFun (Ch26Comoment.momentComponents_preserve_poisson h₁ X Y) p
  have eq₂ := congrFun (Ch26Comoment.momentComponents_preserve_poisson h₂ X Y) p
  unfold poissonBracket at eq₁ eq₂
  rw [(Ch26Comoment.momentComponents_lifts h₁ X).2, (Ch26Comoment.momentComponents_lifts h₁ Y).2] at eq₁
  rw [(Ch26Comoment.momentComponents_lifts h₂ X).2, (Ch26Comoment.momentComponents_lifts h₂ Y).2] at eq₂
  change μ₁ p (lieBracketAtUnit (G := G) X Y) = _ at eq₁
  change μ₂ p (lieBracketAtUnit (G := G) X Y) = _ at eq₂
  exact sub_eq_zero.mpr (eq₁.trans eq₂.symm)

/-- Uniqueness in the actual moment-map model; the direct native comoment
argument works even without compactness or connectedness of the group. -/
theorem momentMap_eq_of_lieH1Vanishes
    (hH : LieH1Vanishes (D := D) (G := G))
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ₁ μ₂ : M → D →L[ℝ] ℝ} (h₁ : IsMomentMap ψ w μ₁) (h₂ : IsMomentMap ψ w μ₂) :
    μ₁ = μ₂ := by
  funext p
  have h : (μ₁ p - μ₂ p).toLinearMap = 0 :=
    hH _ (momentDifference_annihilates_bracket h₁ h₂ p)
  apply ContinuousLinearMap.ext
  intro X
  exact sub_eq_zero.mp (DFunLike.congr_fun h X)

variable [CompactSpace G] [ConnectedSpace G]

/-- Exact proof of the already indexed Theorem 26.5 proposition. -/
theorem momentMapUniquenessStatement_verified
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) :
    momentMapUniquenessStatement ψ w := by
  intro hH _ μ₁ μ₂ h₁ h₂
  exact momentMap_eq_of_lieH1Vanishes hH h₁ h₂

#print axioms momentDifference_annihilates_bracket
#print axioms momentMap_eq_of_lieH1Vanishes
#print axioms momentMapUniquenessStatement_verified
end CannasHarness.Smooth.Ch26MomentUniqueness
