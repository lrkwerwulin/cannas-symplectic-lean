import CannasHarness.CodexAIGCChapter27NormalCoefficient
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! A compact interval gives a uniform derivative bound on a common local
closed ball, hence the first derivative of a Banach-valued parameter integral. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup
open Set Filter Metric MeasureTheory
open scoped Interval Topology

namespace CannasHarness.Smooth.Ch27CompactParameterIntegral

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compactParameterDerivative_bound (D : H × ℝ → H →L[ℝ] E)
    (U : Set H) (hU : IsOpen U) (x : H) (hx : x ∈ U) (a b : ℝ)
    (hD : ContinuousOn D (U ×ˢ uIcc a b)) :
    ∃ r > 0, closedBall x r ⊆ U ∧
      ∃ C : ℝ, ∀ y ∈ closedBall x r, ∀ t ∈ uIcc a b, ‖D (y,t)‖ ≤ C := by
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  have hpos : 0 < s / 2 := half_pos hs
  have hsub' : closedBall x (s / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hs)).trans hsub
  have hK : IsCompact (closedBall x (s / 2) ×ˢ uIcc a b) :=
    (isCompact_closedBall x (s / 2)).prod isCompact_Icc
  have hKC : ContinuousOn (fun y : H × ℝ ↦ ‖D y‖) (closedBall x (s / 2) ×ˢ uIcc a b) :=
    hD.norm.mono (fun y hy ↦ ⟨hsub' hy.1, hy.2⟩)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hKC
  exact ⟨s / 2, hpos, hsub', C, fun y hy t ht ↦ hC (mem_image_of_mem _ ⟨hy, ht⟩)⟩

theorem hasFDerivAt_intervalIntegral_of_joint (F : H × ℝ → E)
    (D : H × ℝ → H →L[ℝ] E) (U : Set H) (hU : IsOpen U) (x : H) (hx : x ∈ U)
    (a b : ℝ) (hF : ContinuousOn F (U ×ˢ uIcc a b))
    (hD : ContinuousOn D (U ×ˢ uIcc a b))
    (hDiff : ∀ y ∈ U, ∀ t ∈ uIcc a b, HasFDerivAt (fun z ↦ F (z,t)) (D (y,t)) y) :
    HasFDerivAt (fun y ↦ ∫ t in a..b, F (y,t)) (∫ t in a..b, D (x,t)) x := by
  obtain ⟨r, hr, hUball, C, hbound⟩ := compactParameterDerivative_bound D U hU x hx a b hD
  have hparam (y : H) (hy : y ∈ U) :
      IntervalIntegrable (fun t : ℝ ↦ F (y,t)) volume a b :=
    (hF.comp ((continuous_const.prodMk continuous_id).continuousOn)
      (fun t ht ↦ ⟨hy, ht⟩)).intervalIntegrable
  have hDpar : IntervalIntegrable (fun t : ℝ ↦ D (x,t)) volume a b :=
    (hD.comp ((continuous_const.prodMk continuous_id).continuousOn)
      (fun t ht ↦ ⟨hx, ht⟩)).intervalIntegrable
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t ↦ F (y,t)) (F' := fun y t ↦ D (y,t)) (s := closedBall x r)
    (bound := fun _ ↦ C) (closedBall_mem_nhds x hr)
    ?_ (hparam x hx) hDpar.aestronglyMeasurable_restrict_uIoc ?_ (intervalIntegrable_const) ?_
  · have hUU : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
    exact hUU.mono (fun y hy ↦ (hparam y hy).aestronglyMeasurable_restrict_uIoc)
  · exact Eventually.of_forall (fun t ht y hy ↦ hbound y hy t (uIoc_subset_uIcc ht))
  · exact Eventually.of_forall (fun t ht y hy ↦ hDiff y (hUball hy) t (uIoc_subset_uIcc ht))

end CannasHarness.Smooth.Ch27CompactParameterIntegral
