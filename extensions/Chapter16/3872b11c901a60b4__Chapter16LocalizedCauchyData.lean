import CannasHarness.Chapter16CauchyTransformSmooth
import CannasHarness.Chapter13MetricChartCutoff

/-! Genuine localization of arbitrary smooth local scalar data, with a
common compact cutoff also for real auxiliary parameters. This constructs
an actual smooth Cauchy-transform candidate, not its missing right-inverse
identity. No extension or compact-support hypothesis is imposed on the
original local data. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16LocalizedCauchyData
open Ch16CauchyTransformSmooth Ch13MetricChartCutoff

/-- An actual compact global smooth datum agreeing with an arbitrary
local smooth datum near the original point, and its actual C∞ transform. -/
theorem local_compact_data (a : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ b : ℂ → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b =ᶠ[𝓝 z₀] a ∧
      ContDiff ℝ ∞ (cauchyTransform b) := by
  obtain ⟨β,hβ,hβK,hβU,hβOne⟩ := exists_contDiff_cutoff hU hz₀
  let b (z : ℂ) := β z • a z
  have hb : ContDiff ℝ ∞ b := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact hβ.contDiffAt.smul ((ha z hz).contDiffAt (hU.mem_nhds hz))
    · have ht : z ∉ tsupport β := fun h => hz (hβU h)
      have hn := (isClosed_tsupport β).isOpen_compl.mem_nhds ht
      have heq : b =ᶠ[𝓝 z] (fun _ : ℂ => (0 : ℂ)) := by
        filter_upwards [hn] with y hy
        change β y • a y = 0
        rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hbK : HasCompactSupport b := hβK.smul_right
  have hNear : b =ᶠ[𝓝 z₀] a := by
    filter_upwards [hβOne] with z hz
    change β z • a z = a z
    rw [hz,one_smul]
  exact ⟨b,hb,hbK,hNear,transform_contDiff b hbK hb⟩

/-- A single actual spatial cutoff works for all auxiliary parameters:
local smooth data are genuinely localized with common compact support,
and the resulting Cauchy transforms are jointly C∞ in parameters and z. -/
theorem local_parameter_compact_data {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (a : P → ℂ → ℂ) {S : Set P} {U : Set ℂ} (hS : IsOpen S) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ (fun q : P × ℂ => a q.1 q.2) (S ×ˢ U)) (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ (K : Set ℂ) (b : P → ℂ → ℂ), IsCompact K ∧
      (∀ p z, p ∈ S → z ∉ K → b p z = 0) ∧
      (∀ p : P, b p =ᶠ[𝓝 z₀] a p) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ => b q.1 q.2) (S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ => cauchyTransform (b q.1) q.2) (S ×ˢ univ) := by
  obtain ⟨β,hβ,hβK,hβU,hβOne⟩ := exists_contDiff_cutoff hU hz₀
  let b (p : P) (z : ℂ) := β z • a p z
  have hSupport (p : P) (z : ℂ) (_ : p ∈ S) (hz : z ∉ tsupport β) : b p z = 0 := by
    change β z • a p z = 0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  have hNear (p : P) : b p =ᶠ[𝓝 z₀] a p := by
    filter_upwards [hβOne] with z hz
    change β z • a p z = a p z
    rw [hz,one_smul]
  have hb : ContDiffOn ℝ ∞ (fun q : P × ℂ => b q.1 q.2) (S ×ˢ univ) := by
    intro q hq
    by_cases hz : q.2 ∈ U
    · have h := (ha q ⟨hq.1,hz⟩).contDiffAt ((hS.prod hU).mem_nhds ⟨hq.1,hz⟩)
      exact ((hβ.comp contDiff_snd).contDiffAt.smul h).contDiffWithinAt
    · have ht : q.2 ∉ tsupport β := fun h => hz (hβU h)
      have hn := continuous_snd.continuousAt.eventually_mem ((isClosed_tsupport β).isOpen_compl.mem_nhds ht)
      have heq : (fun q : P × ℂ => b q.1 q.2) =ᶠ[𝓝 q] (fun _ : P × ℂ => (0 : ℂ)) := by
        filter_upwards [hn] with y hy
        change β y.2 • a y.1 y.2 = 0
        rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  exact ⟨tsupport β,b,hβK,hSupport,hNear,hb,transform_parameter_contDiff hS hβK b hSupport hb⟩

#print axioms local_compact_data
#print axioms local_parameter_compact_data
end CannasHarness.Smooth.Ch16LocalizedCauchyData
