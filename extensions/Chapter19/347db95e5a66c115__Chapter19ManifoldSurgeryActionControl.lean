import CannasHarness.Chapter19NativeSmoothSurgery
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Variation.Ch19ManifoldSurgeryActionControl
open Ch19 Ch19ManifoldActionLocality Ch19NativeChartAction Ch19ActualEndpointChartWindows
open Ch19ActualChartEndcapSurgery Ch19ClosedWindowCompanion Ch19NativeSmoothSurgery
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)
variable {γ η : ℝ → M} {c d : ℝ}

/-- Actual LEFT collar action densities, with no velocity transport or
bounded-action witness supplied: both are derived from actual tangent
chain rule, actual chart-window construction and actual compact control. -/
theorem exists_actual_left_density_bound (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (W : SurgeryWindows (E := E) γ η c d) (hc : η c = γ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < surgeryScale W → ∀ t ∈ Ioo c (c + 2 * ε),
      ‖L (velocityLift (E := E) (surgery W ε) c d t)‖ ≤ C ∧ ‖L (velocityLift (E := E) η c d t)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_left_chart_phase_action_bound L hL W.left_window hc
  refine ⟨C, hC, ?_⟩
  intro ε hε hsmall t ht
  have hLε : ε < W.left_width / 12 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hts : t ∈ Ioo c (leftSeam W) := ⟨ht.1, by dsimp [leftSeam]; linarith [ht.2, hLε, W.left_pos]⟩
  have hlocal : t ∈ Ioo c (c + W.left_width) := ⟨ht.1, hts.2.trans (seams_order W).2.2.2.1⟩
  have hmain : t ∈ Ioo c d := ⟨ht.1, hts.2.trans ((seams_order W).2.1.trans (seams_order W).2.2.1)⟩
  have hy : ContDiffAt ℝ ∞ (leftCoordinate W.left_window ε) t :=
    (leftRounded_smooth _ _ c (c + W.left_width) ε hε W.left_window.gamma_smooth W.left_window.eta_smooth).contDiffAt
      (Icc_mem_nhds hlocal.1 hlocal.2)
  have hyη : ContDiffAt ℝ ∞ ((chartAt E (γ c)) ∘ η) t :=
    W.left_window.eta_smooth.contDiffAt (Icc_mem_nhds hlocal.1 hlocal.2)
  have hηgerm : η =ᶠ[𝓝 t] ((chartAt E (γ c)).symm ∘ ((chartAt E (γ c)) ∘ η)) := by
    filter_upwards [Ioo_mem_nhds hlocal.1 hlocal.2] with x hx
    exact ((chartAt E (γ c)).left_inv (W.left_window.eta_source (Ioo_subset_Icc_self hx))).symm
  have hζ := actual_density_in_chart L (γ c) (surgery W ε) (leftCoordinate W.left_window ε)
    c d c (c + W.left_width) t (surgery_eventually_leftPatch W ε t hts) hy
    (W.left_window.closedBall_subset (leftCoordinate_ball W.left_window ε t (Ioo_subset_Icc_self hlocal))) hmain hlocal
  have hη := actual_density_in_chart L (γ c) η ((chartAt E (γ c)) ∘ η)
    c d c (c + W.left_width) t hηgerm hyη
    (W.left_window.closedBall_subset (W.left_window.eta_ball (Ioo_subset_Icc_self hlocal))) hmain hlocal
  rw [hζ, hη]
  exact hb ε hε t (Ioo_subset_Icc_self hlocal)

/-- Actual RIGHT collar density bound on the original physical time,
not a sign-changed or presumed coordinate action. -/
theorem exists_actual_right_density_bound (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (W : SurgeryWindows (E := E) γ η c d) (hd : η d = γ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < surgeryScale W → ∀ t ∈ Ioo (d - 2 * ε) d,
      ‖L (velocityLift (E := E) (surgery W ε) c d t)‖ ≤ C ∧ ‖L (velocityLift (E := E) η c d t)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_right_chart_phase_action_bound L hL W.right_window hd
  refine ⟨C, hC, ?_⟩
  intro ε hε hsmall t ht
  have hRε : ε < W.right_width / 12 := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hts : t ∈ Ioo (rightSeam W) d := ⟨by dsimp [rightSeam]; linarith [ht.1, hRε, W.right_pos], ht.2⟩
  have hlocal : t ∈ Ioo (d - W.right_width) d := ⟨(seams_order W).2.2.2.2.trans hts.1, ht.2⟩
  have hmain : t ∈ Ioo c d := ⟨((seams_order W).1.trans (seams_order W).2.1).trans hts.1, ht.2⟩
  have hy : ContDiffAt ℝ ∞ (rightCoordinate W.right_window ε) t :=
    (rightRounded_smooth _ _ (d - W.right_width) d ε hε W.right_window.gamma_smooth W.right_window.eta_smooth).contDiffAt
      (Icc_mem_nhds hlocal.1 hlocal.2)
  have hyη : ContDiffAt ℝ ∞ ((chartAt E (γ d)) ∘ η) t :=
    W.right_window.eta_smooth.contDiffAt (Icc_mem_nhds hlocal.1 hlocal.2)
  have hηgerm : η =ᶠ[𝓝 t] ((chartAt E (γ d)).symm ∘ ((chartAt E (γ d)) ∘ η)) := by
    filter_upwards [Ioo_mem_nhds hlocal.1 hlocal.2] with x hx
    exact ((chartAt E (γ d)).left_inv (W.right_window.eta_source (Ioo_subset_Icc_self hx))).symm
  have hζ := actual_density_in_chart L (γ d) (surgery W ε) (rightCoordinate W.right_window ε)
    c d (d - W.right_width) d t (surgery_eventually_rightPatch W ε t hts) hy
    (W.right_window.closedBall_subset (rightCoordinate_ball W.right_window ε t (Ioo_subset_Icc_self hlocal))) hmain hlocal
  have hη := actual_density_in_chart L (γ d) η ((chartAt E (γ d)) ∘ η)
    c d (d - W.right_width) d t hηgerm hyη
    (W.right_window.closedBall_subset (W.right_window.eta_ball (Ioo_subset_Icc_self hlocal))) hmain hlocal
  rw [hζ, hη]
  exact hb ε hε t (Ioo_subset_Icc_self hlocal)

/-- Quantitative actual manifold action convergence: only two shrinking
collars contribute. All action densities and actual tangent velocities
are controlled natively in two different genuine atlas charts. -/
theorem exists_actual_manifold_surgery_action_rate
    (L : TangentBundle I M → ℝ) (hL : Continuous L) (W : SurgeryWindows (E := E) γ η c d)
    (hcd : c < d) (hg : ContMDiffOn R I ∞ γ (Icc c d)) (he : ContMDiffOn R I ∞ η (Icc c d))
    (hc : η c = γ c) (hd : η d = γ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < surgeryScale W →
      ‖manifoldAction L (surgery W ε) c d - manifoldAction L η c d‖ ≤ 4 * C * ε := by
  obtain ⟨CL, hCL, hbL⟩ := exists_actual_left_density_bound L hL W hc
  obtain ⟨CR, hCR, hbR⟩ := exists_actual_right_density_bound L hL W hd
  refine ⟨CL + CR, by linarith, ?_⟩
  intro ε hε hsmall
  let l := c + 2 * ε
  let r := d - 2 * ε
  have hLε : ε < W.left_width / 12 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hcl : c ≤ l := by dsimp [l]; linarith
  have hlr : l ≤ r := by dsimp [l, r]; linarith [W.left_small, W.left_pos]
  have hrd : r ≤ d := by dsimp [r]; linarith
  let f := fun t => L (velocityLift (E := E) (surgery W ε) c d t) - L (velocityLift (E := E) η c d t)
  have hζsmooth := surgery_smoothOn_outer W ε c d hε hsmall hg he
  have hζc : ContinuousOn (fun t => L (velocityLift (E := E) (surgery W ε) c d t)) (Icc c d) :=
    hL.comp_continuousOn (velocityLift_contMDiffOn _ hcd hζsmooth).continuousOn
  have hηc : ContinuousOn (fun t => L (velocityLift (E := E) η c d t)) (Icc c d) :=
    hL.comp_continuousOn (velocityLift_contMDiffOn _ hcd he).continuousOn
  have hfc : ContinuousOn f (Icc c d) := hζc.sub hηc
  have hi (x y : ℝ) (hxy : x ≤ y) (hcx : c ≤ x) (hyd : y ≤ d) : IntervalIntegrable f volume x y := by
    apply ContinuousOn.intervalIntegrable (hfc.mono ?_)
    rw [uIcc_of_le hxy]
    exact Icc_subset_Icc hcx hyd
  have hi0 := hi c l hcl le_rfl (hlr.trans hrd)
  have hi1 := hi l r hlr hcl hrd
  have hi2 := hi r d hrd (hcl.trans hlr) le_rfl
  have hzero : (∫ t in l..r, f t) = 0 := by
    calc
      _ = ∫ _t in l..r, (0 : ℝ) := intervalIntegral.integral_congr_Ioo_of_le hlr (by
        intro t ht
        have htcd : t ∈ Ioo c d := ⟨lt_of_le_of_lt hcl ht.1, lt_of_lt_of_le ht.2 hrd⟩
        have hv := velocityLift_eq_of_germ (E := E) (surgery W ε) η c d c d t
          (surgery_eventually_eta_middle W ε t hε hsmall ht) htcd htcd
        change L (velocityLift (E := E) (surgery W ε) c d t) - L (velocityLift (E := E) η c d t) = 0
        rw [hv, sub_self])
      _ = 0 := by simp
  have hnormL : ‖∫ t in c..l, f t‖ ≤ 4 * CL * ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := 2 * CL) (a := c) (b := l) (f := f) (by
      filter_upwards [(volume : Measure ℝ).ae_ne l] with t htl ht
      rw [uIoc_of_le hcl] at ht
      have hit : t ∈ Ioo c (c + 2 * ε) := ⟨ht.1, lt_of_le_of_ne ht.2 htl⟩
      exact (norm_sub_le _ _).trans (by linarith [(hbL ε hε hsmall t hit).1, (hbL ε hε hsmall t hit).2]))
    rw [abs_of_nonneg (sub_nonneg.mpr hcl)] at h
    dsimp [l] at h ⊢
    nlinarith
  have hnormR : ‖∫ t in r..d, f t‖ ≤ 4 * CR * ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := 2 * CR) (a := r) (b := d) (f := f) (by
      filter_upwards [(volume : Measure ℝ).ae_ne d] with t htd ht
      rw [uIoc_of_le hrd] at ht
      have hit : t ∈ Ioo (d - 2 * ε) d := ⟨ht.1, lt_of_le_of_ne ht.2 htd⟩
      exact (norm_sub_le _ _).trans (by linarith [(hbR ε hε hsmall t hit).1, (hbR ε hε hsmall t hit).2]))
    rw [abs_of_nonneg (sub_nonneg.mpr hrd)] at h
    dsimp [r] at h ⊢
    nlinarith
  have hsplit : (∫ t in c..d, f t) = (∫ t in c..l, f t) + (∫ t in l..r, f t) + (∫ t in r..d, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi0 hi1,
      intervalIntegral.integral_add_adjacent_intervals (hi0.trans hi1) hi2]
  have hdiff : manifoldAction L (surgery W ε) c d - manifoldAction L η c d = ∫ t in c..d, f t := by
    exact (intervalIntegral.integral_sub (hζc.intervalIntegrable_of_Icc hcd.le) (hηc.intervalIntegrable_of_Icc hcd.le)).symm
  rw [hdiff, hsplit, hzero, add_zero]
  exact (norm_add_le _ _).trans (by nlinarith)

/-- Genuine action convergence for the ACTUAL native manifold competitor,
not an assumption about continuity of the action under piecewise pasting. -/
theorem actual_manifold_surgery_action_tendsto
    (L : TangentBundle I M → ℝ) (hL : Continuous L) (W : SurgeryWindows (E := E) γ η c d)
    (hcd : c < d) (hg : ContMDiffOn R I ∞ γ (Icc c d)) (he : ContMDiffOn R I ∞ η (Icc c d))
    (hc : η c = γ c) (hd : η d = γ d) :
    Tendsto (fun ε : ℝ => manifoldAction L (surgery W ε) c d) (𝓝[>] 0) (𝓝 (manifoldAction L η c d)) := by
  obtain ⟨C, hC, hb⟩ := exists_actual_manifold_surgery_action_rate L hL W hcd hg he hc hd
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hrad : 0 < min (surgeryScale W) (δ / (4 * C)) := by
    exact lt_min (surgeryScale_pos W) (by positivity)
  filter_upwards [hpos, (eventually_lt_nhds hrad).filter_mono nhdsWithin_le_nhds] with ε hε hsmall
  have hs : ε < surgeryScale W := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hh : 4 * C * ε < δ := by
    have h := (lt_div_iff₀ (show 0 < 4 * C by positivity)).mp (lt_of_lt_of_le hsmall (min_le_right _ _))
    nlinarith
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  exact (hb ε hε hs).trans_lt hh

#print axioms exists_actual_left_density_bound
#print axioms exists_actual_right_density_bound
#print axioms exists_actual_manifold_surgery_action_rate
#print axioms actual_manifold_surgery_action_tendsto
end CannasHarness.Variation.Ch19ManifoldSurgeryActionControl
