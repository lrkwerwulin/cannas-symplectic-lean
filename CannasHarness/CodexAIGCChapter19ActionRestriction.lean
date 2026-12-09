import CannasHarness.CodexAIGCChapter19ManifoldAction

/-! # Restricting and splitting the manifold action
Cannas da Silva §19.3, physical PDF 123:b010, verified restriction and
splitting lemmas for a smooth path. This does not round corners, glue
paths, or prove the minimum assertion. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Variation.Ch19

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- At every time of a nondegenerate subinterval, restriction
does not change the actual tangent-bundle velocity, including at the
new endpoints. -/
theorem velocityLift_eqOn_subinterval (γ : ℝ → M) {a b c d : ℝ}
    (hc : a ≤ c) (hcd : c < d) (hd : d ≤ b)
    (hγ : ContMDiffOn R I ∞ γ (Icc a b)) :
    EqOn (velocityLift (E := E) γ c d) (velocityLift (E := E) γ a b) (Icc c d) := by
  intro t ht
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc hd
  have hm := (hγ t (hsub ht)).mdifferentiableWithinAt (by simp)
  have hu : UniqueMDiffOn R (Icc c d) := (uniqueDiffOn_Icc hcd).uniqueMDiffOn
  unfold velocityLift
  rw [hm.mfderivWithin_mono (hu t ht) hsub]

/-- The action of the original path splits across a cut. The short action
uses its own within-interval derivative, not the full-interval one. -/
theorem manifoldAction_split (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (γ : ℝ → M) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hγ : ContMDiffOn R I ∞ γ (Icc a b)) :
    manifoldAction L γ a c + manifoldAction L γ c b = manifoldAction L γ a b := by
  let f : ℝ → ℝ := fun t ↦ L (velocityLift (E := E) γ a b t)
  have hf : ContinuousOn f (Icc a b) :=
    hL.comp_continuousOn (velocityLift_contMDiffOn γ (hac.trans hcb) hγ).continuousOn
  have h₁ : manifoldAction L γ a c = ∫ t in a..c, f t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hac.le]
    intro t ht
    exact congrArg L (velocityLift_eqOn_subinterval γ le_rfl hac hcb.le hγ ht)
  have h₂ : manifoldAction L γ c b = ∫ t in c..b, f t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcb.le]
    intro t ht
    exact congrArg L (velocityLift_eqOn_subinterval γ hac.le hcb le_rfl hγ ht)
  rw [h₁, h₂]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc le_rfl hcb.le)).intervalIntegrable_of_Icc hac.le)
    ((hf.mono (Icc_subset_Icc hac.le le_rfl)).intervalIntegrable_of_Icc hcb.le)

#print axioms velocityLift_eqOn_subinterval
#print axioms manifoldAction_split
end CannasHarness.Variation.Ch19
