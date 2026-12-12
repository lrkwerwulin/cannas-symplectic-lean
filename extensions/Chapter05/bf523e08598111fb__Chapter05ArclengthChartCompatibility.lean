import CannasHarness.Chapter05ArclengthReturnSmoothCharts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch05ArclengthChartCompatibility
open Ch05NativeArclengthCharts Ch05NativeQuotientAnnulus

/-- The actual native arclength quotient chart transitions are locally
translations of the first real coordinate. They therefore really form
compatible C-infinity charts; compatibility is NOT an atlas premise. -/
theorem actual_arclength_transition_local_translation (a b : ℝ) (z : ℝ × ℝ)
    (hz : z ∈ (arclengthChart a).source)
    (ht : arclengthChart a z ∈ (arclengthChart b).target) :
    ∃ c : ℝ, (fun y => (arclengthChart b).symm (arclengthChart a y)) =ᶠ[𝓝 z]
      (fun y => (y.1 + c, y.2)) := by
  let r := (arclengthChart b).symm (arclengthChart a z)
  have hr : r ∈ (arclengthChart b).source := (arclengthChart b).map_target ht
  have hz' : z.1 ∈ Ioo a (a + 1) ∧ z.2 ∈ Ioo (-1 : ℝ) 1 := by rwa [arclengthChart_source] at hz
  have hr' : r.1 ∈ Ioo b (b + 1) ∧ r.2 ∈ Ioo (-1 : ℝ) 1 := by rwa [arclengthChart_source] at hr
  have he : arclengthChart b r = arclengthChart a z := (arclengthChart b).right_inv ht
  rw [arclengthChart_apply _ r hr'.2, arclengthChart_apply _ z hz'.2] at he
  have he₁ : (r.1 : AddCircle (1 : ℝ)) = (z.1 : AddCircle (1 : ℝ)) := congrArg Prod.fst he
  have he₂ := congrArg (fun q : QuotientAnnulus => q.2.1) he
  let c := r.1 - z.1
  let g : ℝ × ℝ → ℝ × ℝ := fun y => (y.1 + c, y.2)
  have hg : ContDiff ℝ ∞ g := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hgz : g z = r := by
    apply Prod.ext
    · dsimp [g, c]; ring
    · exact he₂.symm
  have hgs : g z ∈ (arclengthChart b).source := by rw [hgz]; exact hr
  have hs : ∀ᶠ y in 𝓝 z, g y ∈ (arclengthChart b).source :=
    hg.continuous.continuousAt ((arclengthChart b).open_source.mem_nhds hgs)
  have hα : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.2 ∈ Ioo (-1 : ℝ) 1 :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hz'.2)
  refine ⟨c, ?_⟩
  filter_upwards [hs, hα] with y hy hya
  have heq : arclengthChart b (g y) = arclengthChart a y := by
    rw [arclengthChart_apply _ (g y) hya, arclengthChart_apply _ y hya]
    apply Prod.ext
    · change ((y.1 + (r.1 - z.1) : ℝ) : AddCircle (1 : ℝ)) = (y.1 : AddCircle (1 : ℝ))
      rw [AddCircle.coe_add, AddCircle.coe_sub, he₁, sub_self, add_zero]
    · rfl
  rw [← heq]
  exact (arclengthChart b).left_inv hy

/-- Native smooth compatibility on actual overlaps. -/
theorem actual_arclength_transition_contDiffAt (a b : ℝ) (z : ℝ × ℝ)
    (hz : z ∈ (arclengthChart a).source)
    (ht : arclengthChart a z ∈ (arclengthChart b).target) :
    ContDiffAt ℝ ∞ (fun y => (arclengthChart b).symm (arclengthChart a y)) z := by
  obtain ⟨c, hc⟩ := actual_arclength_transition_local_translation a b z hz ht
  have hg : ContDiff ℝ ∞ (fun y : ℝ × ℝ => (y.1 + c, y.2)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  exact hg.contDiffAt.congr_of_eventuallyEq hc

/-- Stronger exact overlap differential: it is the IDENTITY, so the
standard ds wedge dalpha orientation/area coordinates do not change. -/
theorem actual_arclength_transition_derivative_id (a b : ℝ) (z : ℝ × ℝ)
    (hz : z ∈ (arclengthChart a).source)
    (ht : arclengthChart a z ∈ (arclengthChart b).target) :
    HasFDerivAt (fun y => (arclengthChart b).symm (arclengthChart a y))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
  obtain ⟨c, hc⟩ := actual_arclength_transition_local_translation a b z hz ht
  have he : (fun y : ℝ × ℝ => (y.1 + c, y.2)) = fun y => y + (c, 0) := by
    funext y; apply Prod.ext <;> simp
  have hd : HasFDerivAt (fun y : ℝ × ℝ => (y.1 + c, y.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
    rw [he]
    exact (hasFDerivAt_id z).add_const (c, 0)
  exact hd.congr_of_eventuallyEq hc

#print axioms actual_arclength_transition_local_translation
#print axioms actual_arclength_transition_contDiffAt
#print axioms actual_arclength_transition_derivative_id
end CannasHarness.Smooth.Ch05ArclengthChartCompatibility
