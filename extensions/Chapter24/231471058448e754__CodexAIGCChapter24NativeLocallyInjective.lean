import CannasHarness.CodexAIGCChapter23MomentImage
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Topology

namespace CannasHarness.Smooth.Ch24FiniteStabilizer

section
variable {D E M N : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace D M] [TopologicalSpace N] [ChartedSpace E N]

/-- For finite-dimensional boundaryless models, an injective genuine
manifold differential gives an injective ambient map on an open
neighborhood. The proof only uses the actual charts, a continuous linear
left split, and the inverse function theorem on the resulting square map. -/
theorem exists_open_injOn_of_injective_mfderiv {f : M → N} {p : M}
    (hf : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f p)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f p)) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ Set.InjOn f U := by
  let c := chartAt D p
  let b := chartAt E (f p)
  let u := c p
  let F := writtenInExtChartAt 𝓘(ℝ,D) 𝓘(ℝ,E) p f
  have hR : range 𝓘(ℝ,D) = univ := by rw [modelWithCornersSelf_coe,range_id]
  have hF : ContDiffAt ℝ ∞ F u := by
    have h := (contMDiffAt_iff.mp hf).2
    change ContDiffWithinAt ℝ ∞ F (range 𝓘(ℝ,D)) u at h
    rwa [hR,contDiffWithinAt_univ] at h
  have hNative : (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f p : D →L[ℝ] E) = fderiv ℝ F u := by
    unfold mfderiv
    rw [if_pos (hf.mdifferentiableAt (by simp)),hR,fderivWithin_univ]
    rfl
  rw [hNative] at hinj
  obtain ⟨P₀,hP₀⟩ := (fderiv ℝ F u).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let P := P₀.toContinuousLinearMap
  have hPid : P.comp (fderiv ℝ F u) = ContinuousLinearMap.id ℝ D := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun T : D →ₗ[ℝ] D ↦ T v) hP₀
  let k := P ∘ F
  have hkS : ContDiffAt ℝ ∞ k u := P.contDiff.contDiffAt.comp u hF
  have hkD : HasFDerivAt k ((ContinuousLinearEquiv.refl ℝ D : D ≃L[ℝ] D) : D →L[ℝ] D) u := by
    have h := P.hasFDerivAt.comp u ((hF.differentiableAt (by simp)).hasFDerivAt)
    change HasFDerivAt k (ContinuousLinearMap.id ℝ D) u
    rwa [hPid] at h
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hkS.toOpenPartialHomeomorph k hkD hn
  have hu : u ∈ e.source := hkS.mem_toOpenPartialHomeomorph_source hkD hn
  let U := c.source ∩ c ⁻¹' e.source
  have hU : IsOpen U := c.isOpen_inter_preimage e.open_source
  have hp : p ∈ U := ⟨mem_chart_source D p,hu⟩
  have hFF (q : M) (hq : q ∈ c.source) : F (c q) = b (f q) := by
    change b (f (c.symm (c q))) = _
    rw [c.left_inv hq]
  refine ⟨U,hU,hp,?_⟩
  intro q hq q' hq' hEq
  have hFQ : F (c q) = F (c q') := by
    rw [hFF q hq.1,hFF q' hq'.1,hEq]
  have heq : e (c q) = e (c q') := congrArg P hFQ
  exact c.injOn hq.1 hq'.1 (e.injOn hq.2 hq'.2 heq)

end

end CannasHarness.Smooth.Ch24FiniteStabilizer
