import CannasHarness.CodexAIGCChapter20BundleLegendre
import CannasHarness.CodexAIGCChapter19ChartLagrangianSmooth

/-! # The joint derivative in actual Legendre coordinates
Cannas da Silva §20.3, physical PDF 131:b001–b002 (printed p. 123).
This establishes local joint regularity for the vertical derivative
of the actual chart Lagrangian. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch20Bundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)

private def verticalInclusion : E →L[ℝ] E × E :=
  (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)

private def restrictVertical : ((E × E) →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip verticalInclusion

/-- The native vertical derivative in one genuine tangent chart,
with the base coordinate kept fixed. -/
def chartLegendre (F : TangentBundle I M → ℝ) (p : M) (z : E × E) : CotangentModel E :=
  (z.1, fderiv ℝ (fun v : E ↦ Variation.Ch19.chartLagrangian F p (z.1, v)) z.2)

theorem chartLegendre_contDiffOn (F : TangentBundle I M → ℝ)
    (hF : ContMDiff (I : ModelWithCorners ℝ E E).tangent 𝓘(ℝ,ℝ) ∞ F) (p : M) :
    ContDiffOn ℝ ∞ (chartLegendre F p) ((chartAt E p).target ×ˢ (univ : Set E)) := by
  let F₀ := Variation.Ch19.chartLagrangian F p
  let U := (chartAt E p).target ×ˢ (univ : Set E)
  have hU : IsOpen U := (chartAt E p).open_target.prod isOpen_univ
  have h₀ : ContDiffOn ℝ ∞ F₀ U := Variation.Ch19.chartLagrangian_contDiffOn F hF p
  have hD := h₀.fderivWithin (m := ∞) hU.uniqueDiffOn (by simp)
  have hs : ContDiffOn ℝ ∞
      (fun z : E × E ↦ (z.1, restrictVertical (fderivWithin ℝ F₀ U z))) U :=
    contDiff_fst.contDiffOn.prodMk ((restrictVertical (E := E)).contDiff.comp_contDiffOn hD)
  apply hs.congr
  intro z hz
  have hfull : DifferentiableAt ℝ F₀ z :=
    (h₀ z hz).differentiableWithinAt (by simp) |>.differentiableAt (hU.mem_nhds hz)
  have hA : HasFDerivAt (fun v : E ↦ (z.1, v)) verticalInclusion z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hh := (hfull.hasFDerivAt.comp z.2 hA).fderiv
  change (z.1, fderiv ℝ (fun v : E ↦ F₀ (z.1, v)) z.2) =
    (z.1, (fderivWithin ℝ F₀ U z).comp verticalInclusion)
  rw [fderivWithin_of_isOpen hU hz]
  change fderiv ℝ (fun v : E ↦ F₀ (z.1, v)) z.2 = _ at hh
  rw [hh]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Where the fiber Lagrangian is differentiable, the smooth
chart expression is the covector of the actual total-bundle map
expressed by precomposing with the inverse chart derivative. -/
theorem chartLegendre_eq_actualMomentum (F : TangentBundle I M → ℝ)
    (p : M) (z : E × E)
    (h : DifferentiableAt ℝ (fiberLagrangian F ((chartAt E p).symm z.1))
      (show E from mfderiv I I (chartAt E p).symm z.1 z.2)) :
    let B : E →L[ℝ] E := mfderiv I I (chartAt E p).symm z.1
    let v : TangentBundle I M := ⟨(chartAt E p).symm z.1, B z.2⟩
    (chartLegendre F p z).2 =
      (show E →L[ℝ] ℝ from (bundleLegendre F v).snd).comp B := by
  dsimp only
  let B : E →L[ℝ] E := mfderiv I I (chartAt E p).symm z.1
  let f := fiberLagrangian F ((chartAt E p).symm z.1)
  have hf : DifferentiableAt ℝ f (B z.2) := h
  change fderiv ℝ (f ∘ B) z.2 = (fderiv ℝ f (B z.2)).comp B
  exact (hf.hasFDerivAt.comp z.2 B.hasFDerivAt).fderiv

#print axioms chartLegendre_eq_actualMomentum
#print axioms chartLegendre
#print axioms chartLegendre_contDiffOn
end CannasHarness.Smooth.Ch20Bundle
