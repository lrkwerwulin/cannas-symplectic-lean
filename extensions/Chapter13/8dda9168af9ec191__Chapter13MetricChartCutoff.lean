import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Genuine compact chart plateau needed by the original metric tests -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch13MetricChartCutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An actual C∞ scalar with compact support strictly inside an arbitrary
open coordinate region, identically one on a neighborhood of the center. -/
theorem exists_contDiff_cutoff {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      tsupport β ⊆ U ∧ ∀ᶠ x in 𝓝 p, β x = 1 := by
  obtain ⟨b,hbU,hbK,hb,_,hbp⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds hp)
  let β (x : E) := Real.smoothTransition (3 * b x - 1)
  have hβ : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hb).sub contDiff_const)
  have hsub : tsupport β ⊆ tsupport b := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    have hb0 : b x = 0 := image_eq_zero_of_notMem_tsupport hn
    have hβ0 : β x = 0 := by
      change Real.smoothTransition (3 * b x - 1) = 0
      rw [hb0]
      exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    exact hx hβ0
  have hK : HasCompactSupport β := hbK.of_isClosed_subset isClosed_closure hsub
  refine ⟨β,hβ,hK,hsub.trans hbU,?_⟩
  have hn : ∀ᶠ x in 𝓝 p, (2 / 3 : ℝ) < b x :=
    hb.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hbp]; norm_num))
  filter_upwards [hn] with x hx
  apply Real.smoothTransition.one_of_one_le
  linarith

end CannasHarness.Smooth.Ch13MetricChartCutoff
