import CannasHarness.CodexAIGCChapter19ChartAction
import CannasHarness.CodexAIGCChapter19FixedEndpoint

/-! # Restricting a manifold minimizer to chart-contained competitors
Cannas da Silva §19.3, reduction to chart coordinates at PDF 123:b011–b014.
This proves the forward transfer of minimization, not a converse for
competitors leaving the chart. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Variation.Ch19

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

private theorem coordinateAction_congr_Icc (F : E × E → ℝ) {a b : ℝ} (hab : a ≤ b)
    {η ζ : ℝ → E} (h : EqOn η ζ (Icc a b)) :
    Variation.action F η a b = Variation.action F ζ a b := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  change F (η t, derivWithin η (Icc a b) t) = F (ζ t, derivWithin ζ (Icc a b) t)
  rw [derivWithin_congr h (h ht), h ht]

/-- A global fixed-endpoint action minimizer lying wholly in one
genuine chart gives a minimizer against every smooth coordinate
competitor taking values in that chart target. -/
theorem isActionMinimizer_chart_isMinimizing (L : TangentBundle I M → ℝ)
    (p : M) (γ : ℝ → M) {a b : ℝ} (hab : a < b)
    (hmin : IsActionMinimizer L a b (γ a) (γ b) γ)
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) :
    Variation.IsMinimizing (chartAt E p).target (chartLagrangian L p)
      (chartAt E p ∘ γ) a b := by
  let e := chartAt E p
  have hγ := hmin.1.1
  have he : ContMDiffOn I I ∞ e e.source := contMDiffOn_chart
  have hcoord : ContMDiffOn R I ∞ (e ∘ γ) (Icc a b) := he.comp hγ hU
  refine ⟨⟨hcoord.contDiffOn, fun _ ht ↦ e.map_source (hU ht), rfl, rfl⟩, ?_⟩
  intro η hη
  obtain ⟨hηsmooth, hηtarget, hηa, hηb⟩ := hη
  let ζ := e.symm ∘ η
  have hes : ContMDiffOn I I ∞ e.symm e.target := contMDiffOn_chart_symm
  have hζ : ContMDiffOn R I ∞ ζ (Icc a b) := hes.comp hηsmooth.contMDiffOn hηtarget
  have hζU : MapsTo ζ (Icc a b) e.source := fun _ ht ↦ e.map_target (hηtarget ht)
  have hζa : ζ a = γ a := by
    change e.symm (η a) = γ a
    rw [hηa]
    exact e.left_inv (hU ⟨le_rfl, hab.le⟩)
  have hζb : ζ b = γ b := by
    change e.symm (η b) = γ b
    rw [hηb]
    exact e.left_inv (hU ⟨hab.le, le_rfl⟩)
  have hcomp : EqOn (e ∘ ζ) η (Icc a b) := fun _ ht ↦ e.right_inv (hηtarget ht)
  have hle := hmin.2 ζ ⟨hζ, hζa, hζb⟩
  rw [manifoldAction_eq_chartAction L p γ hab hγ hU,
    manifoldAction_eq_chartAction L p ζ hab hζ hζU,
    coordinateAction_congr_Icc _ hab.le hcomp] at hle
  exact hle

#print axioms isActionMinimizer_chart_isMinimizing
end CannasHarness.Variation.Ch19
