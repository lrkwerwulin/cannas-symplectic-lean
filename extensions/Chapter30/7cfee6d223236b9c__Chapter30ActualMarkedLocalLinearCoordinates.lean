import CannasHarness.Chapter30ActualMarkedAmbientFormChart
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The genuine smooth total-space map between two marked bundles is
represented by a smooth CLM family on each actual common bundle
trivialization. The coefficient is spatially obtained from the
real inverse and forward bundle charts. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {W Z E M F N : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,W) ∞ Z]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- The finite-dimensional evaluation criterion in true local
manifold charts, with a single linear-operator target. -/
theorem actual_contMDiffOn_finiteCLM_of_eval [FiniteDimensional ℝ E]
    {f : Z→E→L[ℝ]F} {U : Set Z} (hU : IsOpen U)
    (h : ∀ u : E, ContMDiffOn IZ IN ∞ (fun z ↦ f z u) U) :
    ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]F) ∞ f U := by
  intro z hz
  let V : Set Z := U ∩ (chartAt W z).source
  have hz' : z ∈ V := ⟨hz,mem_chart_source W z⟩
  have hV : IsOpen V := hU.inter (chartAt W z).open_source
  have hsrc : V ⊆ (extChartAt IZ z).source := by rw [extChartAt_source]; exact inter_subset_right
  have hT : MapsTo f V (extChartAt 𝓘(ℝ,E→L[ℝ]F) (0 : E→L[ℝ]F)).source := by
    simp
  have hC : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]F) ∞ f V := by
    apply (contMDiffOn_iff_of_subset_source' hsrc hT).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp]
    apply contDiffOn_clm_apply.mpr
    intro u
    have ht : MapsTo (fun x ↦ f x u) V (extChartAt IN (0 : F)).source := by
      simp
    have hfun := (contMDiffOn_iff_of_subset_source' hsrc ht).1 ((h u).mono inter_subset_left)
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp, Function.comp_def, id] using hfun
  exact ((hC z hz').contMDiffAt (hV.mem_nhds hz')).contMDiffWithinAt

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The actual coordinate expression of the map, using the final
forward chart and original inverse chart, no identification across
different fibres. -/
def actualMarkedChartLinear
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N) (z : Z) : E→L[ℝ]F :=
  (show F→L[ℝ]F from (actualMarkedAmbientFrame i₁ p₁).continuousLinearMapAt ℝ z).comp
    ((L z).comp (show E→L[ℝ]E from (actualMarkedAmbientFrame i₀ p₀).symmL ℝ z))

omit [IsManifold 𝓘(ℝ,W) ∞ Z] in
theorem actual_markedChartLinear_eval
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N) (z : Z) (u : E)
    (hz₀ : z ∈ (actualMarkedAmbientFrame i₀ p₀).baseSet)
    (hz₁ : z ∈ (actualMarkedAmbientFrame i₁ p₁).baseSet) :
    actualMarkedChartLinear i₀ i₁ L p₀ p₁ z u =
      ((actualMarkedAmbientFrame i₁ p₁)
        (actualMarkedLinearTotalMap i₀ i₁ L ((actualMarkedAmbientFrame i₀ p₀).toOpenPartialHomeomorph.symm
          (z,u)))).2 := by
  let e₀ := actualMarkedAmbientFrame i₀ p₀
  let e₁ := actualMarkedAmbientFrame i₁ p₁
  rw [e₀.symm_apply_eq_mk_continuousLinearEquivAt_symm (R:=ℝ) z hz₀ u]
  let x : E := e₀.symmL ℝ z u
  let y : F := L z x
  have he : (show E from (e₀.continuousLinearEquivAt ℝ z hz₀).symm u) = x := rfl
  have hOut : (e₁.continuousLinearMapAt ℝ z) y = (e₁ ⟨z,y⟩).2 :=
    e₁.continuousLinearMapAt_apply_of_mem (R:=ℝ) hz₁ y
  exact hOut.trans (congrArg (fun v : E ↦ (e₁ (⟨z,L z v⟩ : ActualMarkedTangentBundle i₁)).2) he.symm)

theorem actual_markedChartLinear_contMDiffOn [FiniteDimensional ℝ E]
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N)
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L)) :
    ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]F) ∞ (actualMarkedChartLinear i₀ i₁ L p₀ p₁)
      ((actualMarkedAmbientFrame i₀ p₀).baseSet ∩ (actualMarkedAmbientFrame i₁ p₁).baseSet) := by
  let e₀ := actualMarkedAmbientFrame i₀ p₀
  let e₁ := actualMarkedAmbientFrame i₁ p₁
  letI : MemTrivializationAtlas e₀ := actual_markedAmbientFrame_memAtlas i₀ p₀
  letI : MemTrivializationAtlas e₁ := actual_markedAmbientFrame_memAtlas i₁ p₁
  let V := e₀.baseSet ∩ e₁.baseSet
  apply actual_contMDiffOn_finiteCLM_of_eval (e₀.open_baseSet.inter e₁.open_baseSet)
  intro u
  let g : Z→Z×E := fun z ↦ (z,u)
  let j := e₀.toOpenPartialHomeomorph.symm ∘ g
  have hg : ContMDiffOn IZ ((IZ).prod IM) ∞ g V :=
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn
  have htarget : MapsTo g V e₀.target := fun z hz ↦ e₀.mem_target.mpr hz.1
  have hj : ContMDiffOn IZ ((IZ).prod IM) ∞ j V :=
    e₀.contMDiffOn_symm.comp hg htarget
  have hLJ : ContMDiffOn IZ ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L ∘ j) V :=
    hL.comp_contMDiffOn hj
  have hSource : MapsTo (actualMarkedLinearTotalMap i₀ i₁ L ∘ j) V e₁.source := by
    intro z hz
    have hp := e₀.proj_symm_apply (htarget hz)
    apply e₁.mem_source.mpr
    change (j z).proj ∈ e₁.baseSet
    exact hp.symm ▸ hz.2
  have hSnd : ContMDiff ((IZ).prod IN) IN ∞ (Prod.snd : Z×F→F) := contMDiff_snd
  apply (hSnd.comp_contMDiffOn (e₁.contMDiffOn.comp hLJ hSource)).congr
  intro z hz
  exact actual_markedChartLinear_eval i₀ i₁ L p₀ p₁ z u hz.1 hz.2

#print axioms actual_contMDiffOn_finiteCLM_of_eval
#print axioms actual_markedChartLinear_eval
#print axioms actual_markedChartLinear_contMDiffOn
end CannasHarness.Smooth.Ch30ActualMarkedBundles
