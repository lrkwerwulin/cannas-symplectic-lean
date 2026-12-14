import CannasHarness.Chapter30ActualCompactEuclideanTopStokes

/-! Stokes on an actual open Euclidean chart for a form genuinely
supported in a compact subset of the chart. The zero extension is
proved smooth, with rigorous germ control at each off-chart point;
nothing assumes a smooth extension or drops a boundary term. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch30ActualVolumeStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
local notation "F" => (E [⋀^Fin n]→L[ℝ]ℝ)

private theorem actual_compact_open_extension_zero_germ
    (U K : Set E) (hK : IsCompact K) (α : E→F)
    (hz : ∀ x ∈ U, x∉K → α x=0) (x : E) (hx : x∉K) :
    U.indicator α =ᶠ[𝓝 x] (fun _=>0) := by
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
  by_cases h : y∈U
  · rw [indicator_of_mem h,hz y h hy]
  · exact indicator_of_notMem h α

theorem actual_compact_open_zero_extension_smooth_support
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (α : E→F) (hs : ContDiffOn ℝ ∞ α U) (hz : ∀ x ∈ U, x∉K → α x=0) :
    ContDiff ℝ ∞ (U.indicator α) ∧ HasCompactSupport (U.indicator α) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x∈U
    · exact (hs.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy=>indicator_of_mem hy α))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (actual_compact_open_extension_zero_germ U K hK α hz x (fun hxK=>hx (hKU hxK)))
  · apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    by_cases h : x∈U
    · exact hx ((indicator_of_mem h α).trans (hz x h hxK))
    · exact hx (indicator_of_notMem h α)

variable [MeasurableSpace E] [BorelSpace E]

/-- The genuinely restricted Haar integral of the genuine within-chart
exterior derivative is zero with compact support strictly inside the chart. -/
theorem actual_compact_open_euclidean_stokes (μ : Measure E) [μ.IsAddHaarMeasure]
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (α : E→F) (hs : ContDiffOn ℝ ∞ α U) (hz : ∀ x ∈ U, x∉K → α x=0)
    (v : Fin (n+1)→E) :
    (∫ x in U,extDerivWithin α U x v ∂μ)=0 := by
  let A := U.indicator α
  obtain ⟨hAs,hAc⟩ := actual_compact_open_zero_extension_smooth_support U K hU hK hKU α hs hz
  have hin (x : E) (hx : x∈U) : extDeriv A x=extDerivWithin α U x := by
    have he : A =ᶠ[𝓝 x] α :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy=>indicator_of_mem hy α)
    rw [he.extDeriv_eq,extDeriv,extDerivWithin,fderivWithin_of_mem_nhds (hU.mem_nhds hx)]
  have hout (x : E) (hx : x∉U) : extDeriv A x=0 := by
    have he := actual_compact_open_extension_zero_germ U K hK α hz x (fun hxK=>hx (hKU hxK))
    rw [he.extDeriv_eq,extDeriv]
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (Function.const E (0:F)) x)=0
    rw [fderiv_const]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=n) ℝ E ℝ).map_zero
  have hglobal : (∫ x,extDeriv A x v ∂μ)=0 :=
    actual_compact_euclidean_exterior_integral_zero μ A hAs hAc v
  rw [←integral_indicator hU.measurableSet]
  calc
    _ = ∫ x,extDeriv A x v ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change U.indicator (fun y=>extDerivWithin α U y v) x=extDeriv A x v
      by_cases hx : x∈U
      · rw [indicator_of_mem hx,hin x hx]
      · simp only [indicator_of_notMem hx,hout x hx,ContinuousAlternatingMap.coe_zero,Pi.zero_apply]
    _ = 0 := hglobal

#print axioms actual_compact_open_zero_extension_smooth_support
#print axioms actual_compact_open_euclidean_stokes
end CannasHarness.Smooth.Ch30ActualVolumeStokes
