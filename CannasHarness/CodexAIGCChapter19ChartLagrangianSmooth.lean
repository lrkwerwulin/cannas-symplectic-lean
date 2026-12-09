import CannasHarness.CodexAIGCChapter19ChartAction

/-! # Smoothness of the coordinate Lagrangian
Cannas da Silva §19.3, associated tangent coordinates in PDF 123:b011.
This is a checked regularity step for the existing chart reduction, not
a new minimization or path-gluing assertion. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Bundle

namespace CannasHarness.Variation.Ch19

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

/-- On the chart target times the entire model fiber, the actual
coordinate Lagrangian from V122 is smooth whenever the original
Lagrangian is smooth. No extension outside the chart is asserted. -/
theorem chartLagrangian_contDiffOn (L : TangentBundle I M → ℝ)
    (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L) (p : M) :
    ContDiffOn ℝ ∞ (chartLagrangian L p)
      ((chartAt E p).target ×ˢ (univ : Set E)) := by
  let e := chartAt E p
  let s : Set (E × E) := e.target ×ˢ (univ : Set E)
  let D := (tangentBundleModelSpaceDiffeomorph I (⊤ : ℕ∞)).symm
  have he : ContMDiffOn I I ∞ e.symm e.target := contMDiffOn_chart_symm
  have hs : UniqueMDiffOn I e.target := e.open_target.uniqueMDiffOn
  have hT := he.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs
  have hmaps : MapsTo D s ((π E (TangentSpace I)) ⁻¹' e.target) := by
    intro z hz
    exact hz.1
  have hD := hT.comp D.contMDiff.contMDiffOn hmaps
  have hcomp := hL.comp_contMDiffOn hD
  change ContMDiffOn ((I : ModelWithCorners ℝ E E).prod I) R ∞
    (fun z : ModelProd E E ↦ L ⟨e.symm z.1, mfderivWithin I I e.symm e.target z.1 z.2⟩) s at hcomp
  rw [← modelWithCornersSelf_prod] at hcomp
  apply hcomp.contDiffOn.congr
  intro z hz
  change L ⟨e.symm z.1, mfderiv I I e.symm z.1 z.2⟩ =
    L ⟨e.symm z.1, mfderivWithin I I e.symm e.target z.1 z.2⟩
  rw [mfderivWithin_of_mem_nhds (e.open_target.mem_nhds hz.1)]

#print axioms chartLagrangian_contDiffOn
end CannasHarness.Variation.Ch19
