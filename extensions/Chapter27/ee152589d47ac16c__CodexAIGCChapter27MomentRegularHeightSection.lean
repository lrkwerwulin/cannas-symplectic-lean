import CannasHarness.CodexAIGCChapter27MomentComponentChartHessian
import CannasHarness.CodexAIGCChapter27RegularScalarCoordinate
import CannasHarness.CodexAIGCChapter27LinearHeightSection

noncomputable section
open Set ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentRegularHeightSection

open CannasHarness.Chapter27RegularScalarCoordinate CannasHarness.Chapter27LinearHeightSection
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A genuinely regular scalar point has an actual native chart in which
its value difference is a nonzero linear height. -/
theorem manifoldScalar_open_linear_height
    (H : M → ℝ) (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H) (p : M)
    (hreg : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p) ≠ 0) :
    ∃ (g : OpenPartialHomeomorph M E) (L : E →L[ℝ] ℝ) (v : E),
      p ∈ g.source ∧ g p = 0 ∧ L v = 1 ∧
      ∀ q ∈ g.source, H q - H p = L (g q) := by
  let c := chartAt E p
  have hp : p ∈ c.source := mem_chart_source E p
  let y₀ := c p
  have hy₀ : y₀ ∈ c.target := c.map_source hp
  let h : E → ℝ := H ∘ (c.symm : E → M)
  have hh : ContDiffOn ℝ ∞ h c.target := (hH.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
  have hat := (hh.contDiffAt (c.open_target.mem_nhds hy₀)).differentiableAt (by simp)
  let L := fderiv ℝ h y₀
  have hd : HasFDerivAt h L y₀ := hat.hasFDerivAt
  have hL : L ≠ 0 := by
    intro hz
    apply hreg
    have hc : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
    have hcomp := mfderiv_comp p (hat.mdifferentiableAt)
      (hc.mdifferentiableAt hp)
    have heq : h ∘ (c : M → E) =ᶠ[𝓝 p] H := by
      filter_upwards [c.open_source.mem_nhds hp] with x hx
      exact congrArg H (c.left_inv hx)
    change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (h ∘ (c : M → E)) p : E →L[ℝ] ℝ) =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h y₀ : E →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (c : M → E) p) at hcomp
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at hcomp
    change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p : E →L[ℝ] ℝ) =
      L.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (c : M → E) p) at hcomp
    rw [hz, ContinuousLinearMap.zero_comp] at hcomp
    exact hcomp
  obtain ⟨e,v,he,_,he0,hv,heq⟩ :=
    regularScalar_local_linear_coordinate h c.target c.open_target y₀ hy₀ hh L hd hL
  let g := c.trans e
  have hpg : p ∈ g.source := by
    change p ∈ (c.trans e).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hp,he⟩
  refine ⟨g,L,v,hpg,he0,hv,?_⟩
  intro q hq
  change q ∈ (c.trans e).source at hq
  rw [OpenPartialHomeomorph.trans_source] at hq
  have hvq := heq (c q) hq.2
  have hq' : h (c q) = H q := congrArg H (c.left_inv hq.1)
  have hp' : h y₀ = H p := congrArg H (c.left_inv hp)
  rw [hq', hp'] at hvq
  exact hvq.symm

/-- For the actual regular scalar moment component, arbitrarily small open
patches have exact two-sided height interval, continuous center section,
and path-connected nonempty level slices, simultaneously. -/
theorem actualMomentComponent_regular_open_local_height_section (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) ≠ 0),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ (W : Set M), IsOpen W → p ∈ W →
        ∃ (U : Set M) (d : ℝ), 0 < d ∧ IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
          IsPathConnected U ∧ H '' U = Ioo (H p - d) (H p + d) ∧
          (∃ σ : ℝ → M, ContinuousOn σ (H '' U) ∧ σ (H p) = p ∧
            ∀ t ∈ H '' U, σ t ∈ U ∧ H (σ t) = t) ∧
          ∀ h : ℝ, {x ∈ U | H x = h}.Nonempty → IsPathConnected {x ∈ U | H x = h} := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X p hp
  dsimp only
  intro W hW hpW
  let H : M → ℝ := fun q ↦ μ q X
  let B : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := B.contDiff.contMDiff.comp hm.smooth
  obtain ⟨g,L,v,hpg,h0,hv,he⟩ := manifoldScalar_open_linear_height H hH p hp
  exact linearHeightChart_exists_open_section_and_slices g p hpg h0 H L v hv he W hW hpW

end CannasHarness.Smooth.Ch27MomentRegularHeightSection
