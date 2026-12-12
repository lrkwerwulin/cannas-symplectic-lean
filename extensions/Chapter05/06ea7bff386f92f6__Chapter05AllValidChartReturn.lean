import CannasHarness.Chapter05ActualBilliardArea
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05AllValidChartReturn
open Ch05ActualChordGenerating Ch05ActualBilliardArea Ch05NativeArclengthCharts
open Ch05ArclengthReturnSmoothCharts Ch05OriginalChiAnnulus Ch05OriginalChiCircle
open Ch05ArclengthChartCompatibility Ch05GeneratedAreaCalculus

/-- The ACTUAL return is smooth in EVERY valid pair of original native
arclength charts, not just an existential convenient output chart. -/
theorem actual_return_smooth_any_valid_charts
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (ci co : ℝ) (x : ℝ × ℝ)
    (hx : x ∈ (arclengthChart ci).source)
    (ht : chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart ci x) ∈ (arclengthChart co).target) :
    ContDiffAt ℝ ∞ (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co) x := by
  let A := chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId
  have hα : x.2 ∈ Ioo (-1 : ℝ) 1 := by rw [arclengthChart_source] at hx; exact hx.2
  obtain ⟨a, hsx, hta, hsm⟩ := actual_chi_return_smooth_in_native_charts K hK hs χ hχ hb hu hp hId x hα
  let c := x.1 - 1 / 2
  let d := a - 1 / 2
  let G := actualLocalReturn K hK hs χ hχ hb hu hp hId c d
  have heq (y : ℝ × ℝ) (hy : y.2 ∈ Ioo (-1 : ℝ) 1) : arclengthChart ci y = arclengthChart c y := by
    rw [arclengthChart_apply _ y hy, arclengthChart_apply _ y hy]
  have hGs : G x ∈ (arclengthChart d).source := (arclengthChart d).map_target hta
  have hGt : arclengthChart d (G x) ∈ (arclengthChart co).target := by
    change arclengthChart d ((arclengthChart d).symm (A (arclengthChart c x))) ∈ (arclengthChart co).target
    rw [(arclengthChart d).right_inv hta, ← heq x hα]
    exact ht
  have htr := actual_arclength_transition_contDiffAt d co (G x) hGs hGt
  have hc : ContDiffAt ℝ ∞ (fun y => (arclengthChart co).symm (arclengthChart d (G y))) x := htr.comp x hsm
  have hstay : ∀ᶠ y in 𝓝 x, A (arclengthChart c y) ∈ (arclengthChart d).target :=
    (A.continuous.continuousAt.comp ((arclengthChart c).continuousAt hsx))
      ((arclengthChart d).open_target.mem_nhds hta)
  have hin : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.2 ∈ Ioo (-1 : ℝ) 1 :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hα)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hstay, hin] with y hy hαy
  change (arclengthChart co).symm (A (arclengthChart ci y)) =
    (arclengthChart co).symm (arclengthChart d ((arclengthChart d).symm (A (arclengthChart c y))))
  rw [(arclengthChart d).right_inv hy, heq y hαy]

/-- Actual open partial return in one real chart pair. -/
def actualPartialReturn
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (ci co : ℝ) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  ((arclengthChart ci).trans (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId).toOpenPartialHomeomorph).trans
    (arclengthChart co).symm

theorem actualPartialReturn_source_iff
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (ci co : ℝ) (x : ℝ × ℝ) :
    x ∈ (actualPartialReturn K hK hs χ hχ hb hu hp hId ci co).source ↔
      x ∈ (arclengthChart ci).source ∧
      chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart ci x) ∈ (arclengthChart co).target := by
  simp [actualPartialReturn]

theorem actualPartialReturn_apply
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (ci co : ℝ) (x : ℝ × ℝ) :
    actualPartialReturn K hK hs χ hχ hb hu hp hId ci co x =
      actualLocalReturn K hK hs χ hχ hb hu hp hId ci co x := rfl

#print axioms actual_return_smooth_any_valid_charts
#print axioms actualPartialReturn_source_iff
#print axioms actualPartialReturn_apply
end CannasHarness.Smooth.Ch05AllValidChartReturn
