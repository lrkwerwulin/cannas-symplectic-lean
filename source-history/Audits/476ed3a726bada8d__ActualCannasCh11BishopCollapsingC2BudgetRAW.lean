import CannasHarness.Chapter11ActualBishopCollapsingUniformBudget

/-! Literal checks of the mixed jet of the same family and of the
physical budget in its true open/closed-domain positions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter
open scoped Topology
open CannasHarness.Ch11ActualCollapsingBishop
namespace ActualCannasCh11BishopCollapsingC2BudgetRAW

theorem raw_actual_mixed_time_derivative_of_actual_frozen_spatial_fderiv
    {G : ℝ × ℂ → ℂ} {U : Set (ℝ × ℂ)} {V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hG : ContDiffOn ℝ 2 G U)
    (hIn : ∀ z ∈ V, ((0 : ℝ),z) ∈ U)
    (h0 : ∀ z ∈ V, G (0,z) = 0)
    (h1 : ∀ z ∈ V, HasDerivAt (fun s : ℝ => G (s,z)) z 0)
    {z : ℂ} (hz : z ∈ V) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (fun w : ℂ => G (s,w)) z)
      (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hAt : ContDiffAt ℝ 2 G (0,z) :=
    (hG (0,z) (hIn z hz)).contDiffAt (hU.mem_nhds (hIn z hz))
  have hD := actual_disk_mixed_jet_is_actual_time_derivative_of_spatial_jet
    ((hAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  rw [(actual_collapsing_disk_initial_spatial_and_mixed_jets hU hV hG hIn h0 h1 hz).2.2] at hD
  have hCont : Continuous (fun s : ℝ => (s,z)) := Continuous.prodMk_left z
  have hLoc : ∀ᶠ s : ℝ in 𝓝 0, (s,z) ∈ U :=
    hCont.continuousAt.eventually_mem (hU.mem_nhds (hIn z hz))
  apply hD.congr_of_eventuallyEq
  filter_upwards [hLoc] with s hs
  have hS : ContDiffAt ℝ 2 G (s,z) := (hG (s,z) hs).contDiffAt (hU.mem_nhds hs)
  exact (actual_disk_spatial_jet_is_actual_slice_fderiv
    (hS.differentiableAt two_ne_zero)).fderiv

theorem raw_actual_closed_unit_disk_quarter_budget
    {G : ℝ × ℂ → ℂ} {U : Set (ℝ × ℂ)} {V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hVdisk : Metric.closedBall (0 : ℂ) 1 ⊆ V)
    (hG : ContDiffOn ℝ 2 G U)
    (hIn : ∀ z ∈ V, ((0 : ℝ),z) ∈ U)
    (h0 : ∀ z ∈ V, G (0,z) = 0)
    (h1 : ∀ z ∈ V, HasDerivAt (fun s : ℝ => G (s,z)) z 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ rho : ℝ, 0 < rho → rho < δ →
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        (∀ t ∈ Set.Icc (0 : ℝ) rho, (t,z) ∈ U) ∧
        DifferentiableAt ℝ (fun w : ℂ => G (rho,w)) z ∧
        ‖G (rho,z) - rho • z‖ +
          ‖fderiv ℝ (fun w : ℂ => G (rho,w)) z - rho • ContinuousLinearMap.id ℝ ℂ‖
            ≤ rho / 4 := by
  obtain ⟨δ,hδ,hNear⟩ := actual_collapsing_disk_uniform_relative_C1_budget
    hU hV (isCompact_closedBall (0:ℂ) 1) hVdisk hG hIn h0 h1 (by norm_num : 0 < (1:ℝ)/4)
  refine ⟨δ,hδ,fun rho hR hRd z hz => ?_⟩
  obtain ⟨hSeg,hDiff,hNorm⟩ := hNear rho hR hRd z hz
  have he : (1:ℝ)/4 * rho = rho/4 := by ring
  exact ⟨hSeg,hDiff,he ▸ hNorm⟩

#print axioms raw_actual_mixed_time_derivative_of_actual_frozen_spatial_fderiv
#print axioms raw_actual_closed_unit_disk_quarter_budget
end ActualCannasCh11BishopCollapsingC2BudgetRAW
