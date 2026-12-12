import CannasHarness.Chapter06ClosedTimeChartLocalization
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A genuine global model field agreeing on an open chart neighborhood

The cutoff is identically one on an actual open neighborhood, not
merely equal to one at the center. Its compact support stays inside
the original chart. The original model field is not assumed to extend
past that chart. This supplies the autonomous spatial localization
needed before signed Picard, without a missing time-tube provider.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace CannasHarness.Smooth.Ch18PlateauChartExtension

open Ch06ClosedTimeChartLocalization

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine smooth plateau, not just a unit value at the center. -/
theorem exists_compact_plateau {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U) :
    ∃ N K : Set E, IsOpen N ∧ p ∈ N ∧ N ⊆ U ∧ IsCompact K ∧ K ⊆ U ∧
      ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x ∈ N, β x = 1) ∧
        ∀ x ∉ K, β x = 0 := by
  obtain ⟨b, hbU, hbK, hb, _, hbp⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds hp)
  let N := {x : E | (2 / 3 : ℝ) < b x}
  let β (x : E) := Real.smoothTransition (3 * b x - 1)
  have hN : IsOpen N := isOpen_Ioi.preimage hb.continuous
  have hpN : p ∈ N := by change (2 / 3 : ℝ) < b p; rw [hbp]; norm_num
  have hNU : N ⊆ U := by
    intro x hx
    have hx0 : b x ≠ 0 := ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 2 / 3) hx)
    exact hbU (subset_tsupport b (show x ∈ support b from hx0))
  have hβ : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hb).sub contDiff_const)
  refine ⟨N, tsupport b, hN, hpN, hNU, hbK, hbU, β, hβ, ?_, ?_⟩
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    change (2 / 3 : ℝ) < b x at hx
    linarith
  · intro x hx
    have hb0 : b x = 0 := image_eq_zero_of_notMem_tsupport hx
    change Real.smoothTransition (3 * b x - 1) = 0
    rw [hb0]
    exact Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- Every chart-smooth field has an all-model-space C∞ extension
which equals it on an actual open neighborhood of the chosen point,
with a proved compact spatial support inside the original chart. -/
theorem exists_globalSmooth_eqOn_neighborhood {U : Set E} (hU : IsOpen U)
    {p : E} (hp : p ∈ U) (Y : E → F) (hY : ContDiffOn ℝ ∞ Y U) :
    ∃ N K : Set E, IsOpen N ∧ p ∈ N ∧ N ⊆ U ∧ IsCompact K ∧ K ⊆ U ∧
      ∃ Z : E → F, ContDiff ℝ ∞ Z ∧ EqOn Z Y N ∧ ∀ x ∉ K, Z x = 0 := by
  obtain ⟨N, K, hN, hpN, hNU, hK, hKU, β, hβ, hβone, hβzero⟩ :=
    exists_compact_plateau hU hp
  let f (z : ℝ × E) := Y z.2
  have hf : ContDiffOn ℝ ∞ f ((univ : Set ℝ) ×ˢ U) :=
    hY.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  have hRead : ContDiff ℝ ∞ (supportedReadout U β f) := by
    have hh := supportedReadout_contDiffOn (T := (univ : Set ℝ)) hU hK hKU
      β hβ hβzero f hf
    simpa only [univ_prod_univ, contDiffOn_univ] using hh
  let Z (x : E) := supportedReadout U β f (0, x)
  have hZ : ContDiff ℝ ∞ Z := hRead.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨N, K, hN, hpN, hNU, hK, hKU, Z, hZ, ?_, ?_⟩
  · intro x hx
    change supportedReadout U β f (0, x) = Y x
    rw [supportedReadout_eq β f (hNU hx), hβone x hx, one_smul]
  · intro x hx
    exact supportedReadout_zero_off_support β f hβzero hx

end CannasHarness.Smooth.Ch18PlateauChartExtension
