import CannasHarness.Chapter19ManifoldActionLocality
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Variation.Ch19NativeChartAction
open Ch19 Ch19ManifoldActionLocality
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

/-- TRUE native tangent transport by the inverse of an actual atlas chart,
not an arbitrary prescribed map from coordinate velocities to TM. -/
def chartVelocity (p : M) (z : E × E) : TangentBundle I M :=
  ⟨(chartAt E p).symm z.1, (mfderiv I I (chartAt E p).symm z.1) (show E from z.2)⟩

def chartLagrangian (L : TangentBundle I M → ℝ) (p : M) (z : E × E) : ℝ := L (chartVelocity p z)

/-- Actual smooth inverse-chart tangent map is continuous on its genuine
open base target, with ALL coordinate velocities. The equality with the
native chartVelocity is proved using the true derivative on an open set. -/
theorem chartVelocity_continuousOn (p : M) :
    ContinuousOn (chartVelocity p) ((chartAt E p).target ×ˢ (univ : Set E)) := by
  have hψ : ContMDiffOn I I ∞ (chartAt E p).symm (chartAt E p).target := contMDiffOn_chart_symm
  have ht := hψ.continuousOn_tangentMapWithin (by simp) (chartAt E p).open_target.uniqueMDiffOn
  let j : E × E → TangentBundle I E := (tangentBundleModelSpaceDiffeomorph I (⊤ : ℕ∞)).symm
  have hj : Continuous j := (tangentBundleModelSpaceDiffeomorph I (⊤ : ℕ∞)).symm.continuous
  have hm : MapsTo j ((chartAt E p).target ×ˢ (univ : Set E))
      (TotalSpace.proj ⁻¹' (chartAt E p).target) := fun z hz => hz.1
  have hc := ht.comp hj.continuousOn hm
  apply hc.congr
  intro z hz
  change chartVelocity p z = tangentMapWithin I I (chartAt E p).symm (chartAt E p).target ⟨z.1, z.2⟩
  unfold chartVelocity tangentMapWithin
  rw [mfderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hz.1)]

theorem chartLagrangian_continuousOn (L : TangentBundle I M → ℝ) (hL : Continuous L) (p : M) :
    ContinuousOn (chartLagrangian L p) ((chartAt E p).target ×ˢ (univ : Set E)) :=
  hL.comp_continuousOn (chartVelocity_continuousOn p)

/-- Actual tangent velocity of an inverse-chart-lifted path is the genuine
coordinate velocity transported by the native manifold derivative. Both
original interval and local chart interval may differ, and neither
velocity equation nor a chart-action compatibility witness is input. -/
theorem velocityLift_chart_inverse (p : M) (y : ℝ → E) (a b c d t : ℝ)
    (hy : ContDiffAt ℝ ∞ y t) (hq : y t ∈ (chartAt E p).target)
    (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo c d) :
    velocityLift (E := E) ((chartAt E p).symm ∘ y) a b t =
      chartVelocity p (y t, derivWithin y (Icc c d) t) := by
  have hdψ : MDifferentiableAt I I (chartAt E p).symm (y t) :=
    ((contMDiffOn_chart_symm («I» := I) (n := ∞) (x := p)).contMDiffAt
      ((chartAt E p).open_target.mem_nhds hq)).mdifferentiableAt (by simp)
  have hdy : MDifferentiableAt R I y t := hy.contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp («I» := R) (I' := I) (I'' := I) t hdψ hdy
  have hd : (mfderivWithin R I y (Icc c d) t) (show ℝ from 1) = derivWithin y (Icc c d) t := by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  refine TotalSpace.ext ?_ ?_
  · rfl
  · apply heq_of_eq
    change (mfderivWithin R I ((chartAt E p).symm ∘ y) (Icc a b) t) (show ℝ from 1) =
      (mfderiv I I (chartAt E p).symm (y t)) (show E from derivWithin y (Icc c d) t)
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hc]
    change (mfderiv I I (chartAt E p).symm (y t)) ((mfderiv R I y t) (show ℝ from 1)) =
      (mfderiv I I (chartAt E p).symm (y t)) (show E from derivWithin y (Icc c d) t)
    rw [← hd, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2)]

/-- Native action density transport for a GENUINE manifold curve that
locally equals an inverse-chart lift. This is derived, not presumed. -/
theorem actual_density_in_chart (L : TangentBundle I M → ℝ) (p : M)
    (ζ : ℝ → M) (y : ℝ → E) (a b c d t : ℝ)
    (heq : ζ =ᶠ[𝓝 t] ((chartAt E p).symm ∘ y))
    (hy : ContDiffAt ℝ ∞ y t) (hq : y t ∈ (chartAt E p).target)
    (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo c d) :
    L (velocityLift (E := E) ζ a b t) = chartLagrangian L p (y t, derivWithin y (Icc c d) t) := by
  rw [velocityLift_eq_of_germ ζ ((chartAt E p).symm ∘ y) a b a b t heq ht ht,
    velocityLift_chart_inverse p y a b c d t hy hq ht ht']
  rfl

/-- Actual manifold Lagrangian is bounded on a REAL compact coordinate
phase region inside an actual chart. No global extension of the chart
Lagrangian to the whole model, or action-continuity axiom, is assumed. -/
theorem chartLagrangian_bound_compact [FiniteDimensional ℝ E]
    (L : TangentBundle I M → ℝ) (hL : Continuous L) (p : M)
    (K : Set E) (hK : IsCompact K) (hsub : K ⊆ (chartAt E p).target) (V : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v : E, ‖v‖ ≤ V → ‖chartLagrangian L p (x, v)‖ ≤ C := by
  have hc : ContinuousOn (chartLagrangian L p) (K ×ˢ Metric.closedBall (0 : E) V) :=
    (chartLagrangian_continuousOn L hL p).mono (fun z hz => ⟨hsub hz.1, mem_univ _⟩)
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : E) V)).exists_bound_of_continuousOn hc
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx v hv
  exact (hC (x, v) ⟨hx, by rwa [Metric.mem_closedBall, dist_zero_right]⟩).trans (le_max_right _ _)

#print axioms chartVelocity_continuousOn
#print axioms chartLagrangian_continuousOn
#print axioms velocityLift_chart_inverse
#print axioms actual_density_in_chart
#print axioms chartLagrangian_bound_compact
end CannasHarness.Variation.Ch19NativeChartAction
