import CannasHarness.CodexAIGCChapter20BundleLegendreSmooth
import CannasHarness.CodexAIGCChapter20ChartLegendreDerivative
import CannasHarness.CodexAIGCUnnumbered02CotangentSymplectic

/-! # The total Legendre inverse
Cannas da Silva §20.3, PDF 131:b002, Legendre diffeomorphism component. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Bundle Filter Topology

namespace CannasHarness.Smooth.Ch20Bundle

open Ch11ContactAnnihilator
open Variation.Ch19

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)

private def tangentFromCoordinates (a : M) (z : E × E) : TangentBundle I M :=
  ⟨(chartAt E a).symm z.1, mfderiv I I (chartAt E a).symm z.1 z.2⟩

private def cotangentCoordinates (a : M) (q : CotangentBundle E M) : CotangentModel E :=
  (chartAt E a q.proj, coordinateCovector a q)

private theorem tangentFromCoordinates_contMDiffAt (a : M) (z : E × E)
    (hz : z.1 ∈ (chartAt E a).target) :
    ContMDiffAt 𝓘(ℝ,E × E) IT ∞ (tangentFromCoordinates a) z := by
  let e := chartAt E a
  let s : Set (E × E) := e.target ×ˢ (univ : Set E)
  let D := (tangentBundleModelSpaceDiffeomorph I (⊤ : ℕ∞)).symm
  have he : ContMDiffOn I I ∞ e.symm e.target := contMDiffOn_chart_symm
  have hT := he.contMDiffOn_tangentMapWithin (m := ∞) (by simp) e.open_target.uniqueMDiffOn
  have hmaps : MapsTo D s ((π E (TangentSpace I)) ⁻¹' e.target) := fun _ hz' ↦ hz'.1
  have hD := hT.comp D.contMDiff.contMDiffOn hmaps
  change ContMDiffOn ((I : ModelWithCorners ℝ E E).prod I) IT ∞
    (fun w : ModelProd E E ↦
      (⟨e.symm w.1, mfderivWithin I I e.symm e.target w.1 w.2⟩ : TangentBundle I M)) s at hD
  rw [← modelWithCornersSelf_prod] at hD
  have hs : s ∈ nhds z := (e.open_target.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  apply (hD z ⟨hz, mem_univ _⟩ |>.contMDiffAt hs).congr_of_eventuallyEq
  filter_upwards [hs] with w hw
  change (⟨e.symm w.1, mfderiv I I e.symm w.1 w.2⟩ : TangentBundle I M) =
    ⟨e.symm w.1, mfderivWithin I I e.symm e.target w.1 w.2⟩
  rw [mfderivWithin_of_mem_nhds (e.open_target.mem_nhds hw.1)]

private theorem cotangentCoordinates_contMDiffAt (q : CotangentBundle E M) :
    ContMDiffAt IC IC ∞ (cotangentCoordinates q.proj) q := by
  let a := q.proj
  let e := chartAt E a
  have ha : a ∈ e.source := mem_chart_source E a
  have hi : ContMDiffAt IC ((I : ModelWithCorners ℝ E E).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞
      (fun w : CotangentBundle E M ↦ w) q := by
    rw [← modelWithCornersSelf_prod]
    exact contMDiffAt_id
  obtain ⟨hp, hv⟩ := (contMDiffAt_hom_bundle (fun w : CotangentBundle E M ↦ w)).mp hi
  have he : ContMDiffAt I I ∞ e a := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas («I» := 𝓘(ℝ,E)) (n := ∞) a) ha
  have hpair := (he.comp q hp).prodMk hv
  change ContMDiffAt IC ((I : ModelWithCorners ℝ E E).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞ (cotangentCoordinates a) q at hpair
  convert hpair using 1 <;> try rfl
  · exact heq_of_eq (modelWithCornersSelf_prod (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ))
  · exact heq_of_eq chartedSpaceSelf_prod.symm

private theorem chartVelocity_tangentFromCoordinates (a : M) (z : E × E)
    (hz : z.1 ∈ (chartAt E a).target) :
    chartVelocity a (tangentFromCoordinates a z) = z := by
  let e := chartAt E a
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (x := a)
    (show z.1 ∈ (extChartAt I a).target from by
      simpa [extChartAt_target, modelWithCornersSelf_coe_symm] using hz)
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    mfderivWithin_univ] at h
  refine Prod.ext (e.right_inv hz) ?_
  exact congrArg (fun A : E →L[ℝ] E ↦ A z.2) h

private theorem cotangentCoordinates_inj (a : M) {q r : CotangentBundle E M}
    (hq : q.proj ∈ (chartAt E a).source) (hr : r.proj ∈ (chartAt E a).source)
    (h : cotangentCoordinates a q = cotangentCoordinates a r) : q = r := by
  let e := chartAt E a
  have hp : q.proj = r.proj := e.injOn hq hr (congrArg Prod.fst h)
  have hc := congrArg Prod.snd h
  change coordinateCovector a q = coordinateCovector a r at hc
  rcases q with ⟨p, u⟩
  rcases r with ⟨q, v⟩
  change p = q at hp
  subst q
  have ht : p ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hq
  let T := trivializationAt E (TangentSpace I) a
  have he : u = v := by
    ext w
    have hw := congrArg (fun L : E →L[ℝ] ℝ ↦ L (T.continuousLinearMapAt ℝ p w)) hc
    simp only [coordinateCovector, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply] at hw
    change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ p
      (u (T.symmL ℝ p (T.continuousLinearMapAt ℝ p w))) =
      (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ p
      (v (T.symmL ℝ p (T.continuousLinearMapAt ℝ p w))) at hw
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization] at hw
    change u (T.symmL ℝ p (T.continuousLinearMapAt ℝ p w)) =
      v (T.symmL ℝ p (T.continuousLinearMapAt ℝ p w)) at hw
    rwa [T.symmL_continuousLinearMapAt ht] at hw
  cases he
  rfl

private theorem cotangentCoordinates_bundleLegendre (F : TangentBundle I M → ℝ)
    (a : M) (v : TangentBundle I M) (hv : v.proj ∈ (chartAt E a).source)
    (h : DifferentiableAt ℝ (fiberLagrangian F v.proj) (show E from v.snd)) :
    cotangentCoordinates a (bundleLegendre F v) = chartLegendre F a (chartVelocity a v) :=
  Prod.ext rfl (coordinateCovector_bundleLegendre F a v hv h)

/-- The actual total Legendre map is a genuine smooth diffeomorphism
under the printed global smoothness and fiber hypotheses. -/
theorem bundleLegendre_exists_diffeomorph [FiniteDimensional ℝ E]
    (F : TangentBundle I M → ℝ)
    (hF : ContMDiff IT 𝓘(ℝ,ℝ) ∞ F)
    (hfiber : ∀ p : M, Legendre.HessianPositive (fiberLagrangian F p))
    (hS : ∀ p : M, Legendre.stabilitySet (fiberLagrangian F p) = univ) :
    ∃ e : TangentBundle I M ≃ₘ⟮IT,IC⟯ CotangentBundle E M,
      (e : TangentBundle I M → CotangentBundle E M) = bundleLegendre F := by
  let bij := bundleLegendre_bijective F hfiber hS
  let e := Equiv.ofBijective (bundleLegendre F) bij
  have hdiff (p : M) : Differentiable ℝ (fiberLagrangian F p) :=
    (hfiber p).1.differentiable (by simp)
  refine ⟨⟨e, bundleLegendre_contMDiff F hF hdiff, ?_⟩, rfl⟩
  intro q
  let v := e.symm q
  let a := q.proj
  let c := chartAt E a
  have hq : bundleLegendre F v = q := e.apply_symm_apply q
  have hva : v.proj = a := congrArg (fun q : CotangentBundle E M ↦ q.proj) hq
  have hsrc : a ∈ c.source := mem_chart_source E a
  have hvsrc : v.proj ∈ c.source := hva.symm ▸ hsrc
  let z := chartVelocity a v
  have hz : z.1 ∈ c.target := c.map_source hvsrc
  obtain ⟨lh, hzsrc, hlmap, hlsm⟩ := chartLegendre_hasLocalSmoothInverse F hF hfiber a z hz
  have hw : cotangentCoordinates a q = chartLegendre F a z := by
    rw [← hq]
    exact cotangentCoordinates_bundleLegendre F a v hvsrc (hdiff _ _)
  have htgt : cotangentCoordinates a q ∈ lh.target := by
    rw [hw, ← hlmap]
    exact lh.map_source hzsrc
  have hinv : lh.symm (cotangentCoordinates a q) = z := by
    rw [hw, ← hlmap]
    exact lh.left_inv hzsrc
  let g := fun r : CotangentBundle E M ↦ tangentFromCoordinates a (lh.symm (cotangentCoordinates a r))
  have hlc : ContMDiffAt IC 𝓘(ℝ,E × E) ∞
      (fun r : CotangentBundle E M ↦ lh.symm (cotangentCoordinates a r)) q :=
    ((hw.symm ▸ hlsm).contMDiffAt).comp q (cotangentCoordinates_contMDiffAt q)
  have hg : ContMDiffAt IC IT ∞ g q :=
    (tangentFromCoordinates_contMDiffAt a _ (hinv.symm ▸ hz)).comp q hlc
  apply hg.congr_of_eventuallyEq
  have hnear₁ : ∀ᶠ r : CotangentBundle E M in nhds q, r.proj ∈ c.source :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).continuousAt
      (c.open_source.mem_nhds hsrc)
  have hnear₂ : ∀ᶠ r : CotangentBundle E M in nhds q, cotangentCoordinates a r ∈ lh.target :=
    (cotangentCoordinates_contMDiffAt q).continuousAt (lh.open_target.mem_nhds htgt)
  have hnear₃ : ∀ᶠ r : CotangentBundle E M in nhds q,
      (lh.symm (cotangentCoordinates a r)).1 ∈ c.target :=
    (continuous_fst.continuousAt.comp hlc.continuousAt) (c.open_target.mem_nhds (by change (lh.symm (cotangentCoordinates a q)).1 ∈ c.target; rw [hinv]; exact hz))
  filter_upwards [hnear₁, hnear₂, hnear₃] with r hr hrT hrU
  apply bij.1
  change bundleLegendre F (e.symm r) = bundleLegendre F (g r)
  rw [show bundleLegendre F (e.symm r) = r from e.apply_symm_apply r]
  have hgsrc : (g r).proj ∈ c.source := c.map_target hrU
  apply cotangentCoordinates_inj a hr hgsrc
  rw [cotangentCoordinates_bundleLegendre F a _ hgsrc (hdiff _ _)]
  unfold g
  rw [chartVelocity_tangentFromCoordinates a _ hrU, ← hlmap]
  exact (lh.right_inv hrT).symm

#print axioms bundleLegendre_exists_diffeomorph
#print axioms tangentFromCoordinates_contMDiffAt
#print axioms cotangentCoordinates_contMDiffAt
end CannasHarness.Smooth.Ch20Bundle
