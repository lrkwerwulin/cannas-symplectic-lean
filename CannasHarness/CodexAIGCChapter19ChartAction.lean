import CannasHarness.CodexAIGCChapter19ManifoldAction

/-! # The velocity lift in one actual manifold chart
Cannas da Silva §19.3, physical PDF 123:b011–b014. -/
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

/-- The tangent-coordinate description sends the tangent vector through
the derivative of the chosen genuine chart. -/
def chartVelocity (p : M) (v : TangentBundle I M) : E × E :=
  (chartAt E p v.proj, mfderiv I I (chartAt E p) v.proj v.snd)

/-- The source coordinate formula for the same lifted path. It holds
also at time endpoints, by uniqueness of the within derivative on
the nondegenerate interval. The path lies in the open chart source
on the whole closed interval, not just in its interior. -/
theorem chartVelocity_velocityLift (p : M) (γ : ℝ → M) {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b)
    (hγ : ContMDiffOn R I ∞ γ (Icc a b))
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) :
    chartVelocity p (velocityLift (E := E) γ a b t) =
      ((chartAt E p ∘ γ) t, derivWithin (chartAt E p ∘ γ) (Icc a b) t) := by
  let e := chartAt E p
  have he : ContMDiffOn I I ∞ e e.source := contMDiffOn_chart
  have hs : e.source ∈ nhds (γ t) := e.open_source.mem_nhds (hU ht)
  have hde : MDifferentiableWithinAt I I e e.source (γ t) :=
    (he _ (hU ht)).mdifferentiableWithinAt (by simp)
  have hdγ := (hγ t ht).mdifferentiableWithinAt (by simp)
  have hu : UniqueMDiffOn R (Icc a b) := (uniqueDiffOn_Icc hab).uniqueMDiffOn
  have hcomp := mfderivWithin_comp t hde hdγ hU (hu t ht)
  rw [mfderivWithin_of_mem_nhds hs, mfderivWithin_eq_fderivWithin] at hcomp
  change (e (γ t), (show E from mfderiv I I e (γ t)
    (mfderivWithin R I γ (Icc a b) t (show ℝ from 1)))) =
      (e (γ t), derivWithin (e ∘ γ) (Icc a b) t)
  refine Prod.ext ?_ ?_
  · rfl
  · exact (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) hcomp).symm

/-- Coordinate Lagrangian, evaluated using the derivative of the
inverse chart on the velocity coordinate. -/
def chartLagrangian (L : TangentBundle I M → ℝ) (p : M) (z : E × E) : ℝ :=
  L ⟨(chartAt E p).symm z.1, mfderiv I I (chartAt E p).symm z.1 z.2⟩

theorem chartLagrangian_chartVelocity (L : TangentBundle I M → ℝ)
    (p : M) (v : TangentBundle I M) (hv : v.proj ∈ (chartAt E p).source) :
    chartLagrangian L p (chartVelocity p v) = L v := by
  let e := chartAt E p
  have he : e.symm (e v.proj) = v.proj := e.left_inv hv
  have hc := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (x := p) (show v.proj ∈ (extChartAt I p).source from by rwa [extChartAt_source])
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    mfderivWithin_univ] at hc
  unfold chartLagrangian
  apply congrArg L
  cases v with
  | mk q u =>
    change (⟨e.symm (e q), mfderiv I I e.symm (e q) (mfderiv I I e q u)⟩ :
      TangentBundle I M) = ⟨q,u⟩
    exact Bundle.TotalSpace.ext he (by
      have hu := congrArg (fun A : E →L[ℝ] E ↦ A (show E from u)) hc
      exact heq_of_eq hu)

theorem manifoldAction_eq_chartAction (L : TangentBundle I M → ℝ)
    (p : M) (γ : ℝ → M) {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn R I ∞ γ (Icc a b))
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) :
    manifoldAction L γ a b =
      Variation.action (chartLagrangian L p) (chartAt E p ∘ γ) a b := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  change L (velocityLift (E := E) γ a b t) =
    chartLagrangian L p ((chartAt E p ∘ γ) t,
      derivWithin (chartAt E p ∘ γ) (Icc a b) t)
  rw [← chartVelocity_velocityLift p γ hab ht hγ hU]
  exact (chartLagrangian_chartVelocity L p _ (hU ht)).symm

#print axioms chartLagrangian
#print axioms chartLagrangian_chartVelocity
#print axioms manifoldAction_eq_chartAction
#print axioms chartVelocity
#print axioms chartVelocity_velocityLift
end CannasHarness.Variation.Ch19
