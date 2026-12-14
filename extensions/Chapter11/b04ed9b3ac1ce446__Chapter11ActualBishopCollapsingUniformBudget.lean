import CannasHarness.Chapter11ActualBishopCollapsingMixedJet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single common positive scale for the same actual disk family.
The real (C^2) estimate uses compactness of the spatial set and actual
mean-value estimates on each full segment inside the original open set. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter Function
open scoped Topology
namespace CannasHarness.Ch11ActualCollapsingBishop

private theorem actual_real_segment_relative_defect
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {rho eps : ℝ} (hR : 0 ≤ rho) (c : F) (h0 : f 0 = 0)
    (hDer : ∀ t ∈ Set.Icc (0 : ℝ) rho, HasDerivAt f (f' t) t)
    (hSmall : ∀ t ∈ Set.Icc (0 : ℝ) rho, ‖f' t - c‖ ≤ eps) :
    ‖f rho - rho • c‖ ≤ eps * rho := by
  let g (t : ℝ) : F := f t - t • c
  have h0g : g 0 = 0 := by simp [g,h0]
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) rho, HasDerivWithinAt g (f' t - c) (Set.Icc 0 rho) t := by
    intro t ht
    have hLin : HasDerivAt (fun u : ℝ => u • c) c t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const c
    exact ((hDer t ht).sub hLin).hasDerivWithinAt
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hg
    (fun t ht => hSmall t (Ico_subset_Icc_self ht)) rho (right_mem_Icc.mpr hR)
  rw [h0g, sub_zero, sub_zero] at he
  exact he

/-- One genuine open-tube scale, not a point-dependent window. At this
level K need only be compact; the closed unit disk is the application. -/
theorem actual_collapsing_disk_original_open_common_scale
    {G : ActualDiskTimeSpace → ℂ} {U : Set ActualDiskTimeSpace} {V K : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hG : ContDiffOn ℝ 2 G U)
    (hInitialIn : ∀ z ∈ V, ((0 : ℝ), z) ∈ U)
    (hCollapse : ∀ z ∈ V, G (0,z) = 0)
    (hInitial : ∀ z ∈ V, HasDerivAt (fun s : ℝ => G (s,z)) z 0)
    {eps : ℝ} (hEps : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, ‖t‖ < δ → ∀ z ∈ K, (t,z) ∈ U ∧
      ‖actualDiskTimeVelocity G (t,z) - z‖ < eps ∧
      ‖actualDiskMixedTimeSpaceJet G (t,z) - ContinuousLinearMap.id ℝ ℂ‖ < eps := by
  obtain ⟨hCTime,hCMixed⟩ := actual_disk_temporal_and_mixed_readouts_continuous_on_original_open hU hG
  let T : ActualDiskTimeSpace → ℝ := fun p => ‖actualDiskTimeVelocity G p - p.2‖
  let S : ActualDiskTimeSpace → ℝ := fun p =>
    ‖actualDiskMixedTimeSpaceJet G p - ContinuousLinearMap.id ℝ ℂ‖
  have hOnT : ContinuousOn T U := (hCTime.sub continuous_snd.continuousOn).norm
  have hOnS : ContinuousOn S U := (hCMixed.sub continuousOn_const).norm
  have hLocal (z : ℂ) (hz : z ∈ K) :
      ∀ᶠ p : ActualDiskTimeSpace in 𝓝 ((0 : ℝ), z), p ∈ U ∧ T p < eps ∧ S p < eps := by
    have hzV := hKV hz
    have hp := hInitialIn z hzV
    have hu := hU.mem_nhds hp
    obtain ⟨ht0,_,hs0⟩ := actual_collapsing_disk_initial_spatial_and_mixed_jets
      hU hV hG hInitialIn hCollapse hInitial hzV
    have hT0 : T (0,z) < eps := by simpa only [T,ht0,sub_self,norm_zero] using hEps
    have hS0 : S (0,z) < eps := by simpa only [S,hs0,sub_self,norm_zero] using hEps
    have ht := ((hOnT (0,z) hp).continuousAt hu).tendsto.eventually (gt_mem_nhds hT0)
    have hs := ((hOnS (0,z) hp).continuousAt hu).tendsto.eventually (gt_mem_nhds hS0)
    filter_upwards [hu,ht,hs] with p hp' hT hS using ⟨hp',hT,hS⟩
  have hEvent : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, (t,z) ∈ U ∧ T (t,z) < eps ∧ S (t,z) < eps :=
    hK.eventually_forall_of_forall_eventually hLocal
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hEvent
  exact ⟨δ,hδ,fun t ht z hz => hδ' (by simpa only [dist_zero_right] using ht) z hz⟩

/-- The given C² family has an arbitrarily small relative C¹ error as the
physical scale shrinks. The derivative in the budget is the actual
spatial fderiv of G frozen at the same positive scale. -/
theorem actual_collapsing_disk_uniform_relative_C1_budget
    {G : ActualDiskTimeSpace → ℂ} {U : Set ActualDiskTimeSpace} {V K : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hG : ContDiffOn ℝ 2 G U)
    (hInitialIn : ∀ z ∈ V, ((0 : ℝ), z) ∈ U)
    (hCollapse : ∀ z ∈ V, G (0,z) = 0)
    (hInitial : ∀ z ∈ V, HasDerivAt (fun s : ℝ => G (s,z)) z 0)
    {eps : ℝ} (hEps : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ rho : ℝ, 0 < rho → rho < δ → ∀ z ∈ K,
      (∀ t ∈ Set.Icc (0 : ℝ) rho, (t,z) ∈ U) ∧
      DifferentiableAt ℝ (fun w : ℂ => G (rho,w)) z ∧
      ‖G (rho,z) - rho • z‖ +
        ‖fderiv ℝ (fun w : ℂ => G (rho,w)) z - rho • ContinuousLinearMap.id ℝ ℂ‖
          ≤ eps * rho := by
  obtain ⟨δ,hδ,hNear⟩ := actual_collapsing_disk_original_open_common_scale
    hU hV hK hKV hG hInitialIn hCollapse hInitial (by linarith : 0 < eps/2)
  refine ⟨δ,hδ,fun rho hrho hRδ z hz => ?_⟩
  have hNear' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) rho) :
      (t,z) ∈ U ∧ ‖actualDiskTimeVelocity G (t,z) - z‖ < eps/2 ∧
      ‖actualDiskMixedTimeSpaceJet G (t,z) - ContinuousLinearMap.id ℝ ℂ‖ < eps/2 := by
    have hNorm : ‖t‖ < δ := by
      rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact ht.2.trans_lt hRδ
    exact hNear t hNorm z hz
  have hAt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) rho) : ContDiffAt ℝ 2 G (t,z) :=
    (hG (t,z) (hNear' t ht).1).contDiffAt (hU.mem_nhds (hNear' t ht).1)
  have hTime (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) rho) :
      HasDerivAt (fun s : ℝ => G (s,z)) (actualDiskTimeVelocity G (t,z)) t :=
    actual_disk_time_velocity_is_actual_real_derivative ((hAt t ht).differentiableAt two_ne_zero)
  have hMixed (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) rho) :
      HasDerivAt (fun s : ℝ => actualDiskSpaceJet G (s,z)) (actualDiskMixedTimeSpaceJet G (t,z)) t :=
    actual_disk_mixed_jet_is_actual_time_derivative_of_spatial_jet
      (((hAt t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  obtain ⟨_,h0Jet,_⟩ := actual_collapsing_disk_initial_spatial_and_mixed_jets
    hU hV hG hInitialIn hCollapse hInitial (hKV hz)
  have hD := actual_disk_spatial_jet_is_actual_slice_fderiv
    ((hAt rho (right_mem_Icc.mpr hrho.le)).differentiableAt two_ne_zero)
  have hValue := actual_real_segment_relative_defect hrho.le z (hCollapse z (hKV hz)) hTime
    (fun t ht => (hNear' t ht).2.1.le)
  have hJet := actual_real_segment_relative_defect hrho.le (ContinuousLinearMap.id ℝ ℂ) h0Jet hMixed
    (fun t ht => (hNear' t ht).2.2.le)
  refine ⟨fun t ht => (hNear' t ht).1,hD.differentiableAt,?_⟩
  rw [hD.fderiv]
  calc
    _ ≤ eps/2 * rho + eps/2 * rho := add_le_add hValue hJet
    _ = _ := by ring

#print axioms actual_collapsing_disk_original_open_common_scale
#print axioms actual_collapsing_disk_uniform_relative_C1_budget
end CannasHarness.Ch11ActualCollapsingBishop
