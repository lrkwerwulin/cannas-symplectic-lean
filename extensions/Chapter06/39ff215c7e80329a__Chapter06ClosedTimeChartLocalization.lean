import CannasHarness.Chapter06EuclideanClosedTimeExtension

/-!
# Chart localization before the native closed-time extension

Multiplying an original field by a spatial cutoff supported strictly
inside a chart, then setting it zero outside that chart, gives a smooth
function on the entire closed-time slab. This establishes the exact
support bookkeeping needed to apply the proved local Borel extension.
There is no assumed extension of the original unweighted field past
the chart boundary or past the closed time endpoints.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch06ClosedTimeChartLocalization

open Ch06EuclideanClosedTimeExtension

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The cutoff readout, with actual zero values outside its chart. -/
def supportedReadout (U : Set E) (β : E → ℝ) (f : ℝ × E → F) (z : ℝ × E) : F := by
  classical
  exact if z.2 ∈ U then β z.2 • f z else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem supportedReadout_eq {U : Set E} (β : E → ℝ) (f : ℝ × E → F)
    {z : ℝ × E} (hz : z.2 ∈ U) :
    supportedReadout U β f z = β z.2 • f z := by
  simp only [supportedReadout, if_pos hz]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem supportedReadout_zero_off_support {U K : Set E} (β : E → ℝ)
    (f : ℝ × E → F) (hβzero : ∀ x ∉ K, β x = 0)
    {z : ℝ × E} (hz : z.2 ∉ K) :
    supportedReadout U β f z = 0 := by
  by_cases hu : z.2 ∈ U
  · rw [supportedReadout_eq β f hu, hβzero z.2 hz, zero_smul]
  · simp only [supportedReadout, if_neg hu]

/-- A compact spatial support strictly inside an open chart is enough
for closed-time smoothness after zero extension to the model space. -/
theorem supportedReadout_contDiffOn
    {T : Set ℝ} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (β : E → ℝ) (hβ : ContDiff ℝ ∞ β) (hβzero : ∀ x ∉ K, β x = 0)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f (T ×ˢ U)) :
    ContDiffOn ℝ ∞ (supportedReadout U β f) (T ×ˢ (univ : Set E)) := by
  intro z hz
  by_cases hy : z.2 ∈ U
  · have hloc : ContDiffWithinAt ℝ ∞
        (fun q : ℝ × E => β q.2 • f q) (T ×ˢ U) z :=
      ((hβ.comp contDiff_snd).contDiffWithinAt).smul (hf z ⟨hz.1, hy⟩)
    have he : T ×ˢ U =ᶠ[𝓝 z] T ×ˢ (univ : Set E) := by
      filter_upwards [(hU.preimage continuous_snd).mem_nhds hy] with q hq
      apply propext
      change (q.1 ∈ T ∧ q.2 ∈ U) ↔ (q.1 ∈ T ∧ q.2 ∈ (univ : Set E))
      exact ⟨fun h => ⟨h.1, mem_univ _⟩, fun h => ⟨h.1, hq⟩⟩
    have heval : supportedReadout U β f =ᶠ[𝓝 z]
        (fun q : ℝ × E => β q.2 • f q) := by
      filter_upwards [(hU.preimage continuous_snd).mem_nhds hy] with q hq
      exact supportedReadout_eq β f hq
    exact (hloc.congr_set he).congr_of_eventuallyEq
      (heval.filter_mono nhdsWithin_le_nhds) (supportedReadout_eq β f hy)
  · have hzK : z.2 ∉ K := fun h => hy (hKU h)
    have hKc : IsOpen Kᶜ := hK.isClosed.isOpen_compl
    have heval : supportedReadout U β f =ᶠ[𝓝 z] (fun _ => (0 : F)) := by
      filter_upwards [(hKc.preimage continuous_snd).mem_nhds hzK] with q hq
      exact supportedReadout_zero_off_support β f hβzero hq
    exact (contDiffWithinAt_const (c := (0 : F))).congr_of_eventuallyEq
      (heval.filter_mono nhdsWithin_le_nhds)
      (supportedReadout_zero_off_support β f hβzero hzK)

/-- Each actual compactly supported chart contribution has an all-real
smooth extension preserving that same support. The equality is only
claimed on the original closed time strip and actual chart target. -/
theorem exists_extended_chart_contribution [CompleteSpace F]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (β : E → ℝ) (hβ : ContDiff ℝ ∞ β) (hβzero : ∀ x ∉ K, β x = 0)
    (f : ℝ × E → F)
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ U)) :
    ∃ g : ℝ × E → F, ContDiff ℝ ∞ g ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, g (t, x) = β x • f (t, x)) ∧
      ∀ t x, x ∉ K → g (t, x) = 0 := by
  obtain ⟨g, hg, heq, hgzero⟩ := exists_smooth_extension_of_compact_spatial_support
    (supportedReadout U β f)
    (supportedReadout_contDiffOn hU hK hKU β hβ hβzero f hf)
    K hK (fun t _ x hx => supportedReadout_zero_off_support β f hβzero hx)
  refine ⟨g, hg, ?_, hgzero⟩
  intro t ht x hx
  exact (heq (show (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set E) from
    ⟨ht, mem_univ x⟩)).trans (supportedReadout_eq β f hx)

end CannasHarness.Smooth.Ch06ClosedTimeChartLocalization
