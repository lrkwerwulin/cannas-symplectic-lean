import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! Native finite-dimensional injective differential gives an ACTUAL open
neighborhood of injectivity. This is proved in the given charts using a
continuous left inverse and the inverse-function theorem, not assumed as
an immersion/local-embedding hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.NativeInjectiveDifferentialLocal

variable {D E G M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The selected neighborhood has the original manifold topology. -/
theorem exists_open_injOn_of_injective_mfderiv (f : G → M) (p : G)
    (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f p)) :
    ∃ W : Set G, IsOpen W ∧ p ∈ W ∧ InjOn f W := by
  letI : CompleteSpace D := FiniteDimensional.complete ℝ D
  let c := chartAt E (f p)
  let d := chartAt D p
  let a : G → E := c ∘ f
  let g : D → E := a ∘ d.symm
  let x := d p
  let U := d.target ∩ (f ∘ d.symm) ⁻¹' c.source
  have hdp : p ∈ d.source := mem_chart_source D p
  have hcp : f p ∈ c.source := mem_chart_source E (f p)
  have hx : x ∈ d.target := d.map_source hdp
  have hdx : d.symm x = p := d.left_inv hdp
  have hxU : x ∈ U := ⟨hx,by change f (d.symm x) ∈ c.source; rwa [hdx]⟩
  have hmid : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (f ∘ d.symm) d.target :=
    hf.comp_contMDiffOn contMDiffOn_chart_symm
  have hU : IsOpen U := hmid.continuousOn.isOpen_inter_preimage d.open_target c.open_source
  have hg : ContDiffOn ℝ ∞ g U :=
    (contMDiffOn_chart.comp (hmid.mono inter_subset_left) (fun _ hy ↦ hy.2)).contDiffOn
  have hcd : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart (f p)
  have hdd : d.MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,D) := mdifferentiable_chart p
  let C : E ≃L[ℝ] E := hcd.mfderiv hcp
  let Q : D ≃L[ℝ] D := hdd.symm.mfderiv hx
  let T : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) a p
  have hT : T = C.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f p) :=
    mfderiv_comp p (hcd.mdifferentiableAt hcp) (hf.mdifferentiableAt (by simp))
  have hTi : Function.Injective T := by
    rw [hT]
    exact C.injective.comp hinj
  have ha : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) a p :=
    (hcd.mdifferentiableAt hcp).comp p (hf.mdifferentiableAt (by simp))
  have hder : fderiv ℝ g x = T.comp Q.toContinuousLinearMap := by
    have hh := mfderiv_comp x (hdx ▸ ha) (hdd.mdifferentiableAt_symm hx)
    rw [hdx,mfderiv_eq_fderiv] at hh
    exact hh
  have hgi : Function.Injective (fderiv ℝ g x) := by
    rw [hder]
    exact hTi.comp Q.injective
  obtain ⟨P,hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hgi
  let F : D → D := P ∘ g
  have hF : ContDiffOn ℝ ∞ F U := P.contDiff.comp_contDiffOn hg
  have hgAt : ContDiffAt ℝ ∞ g x := (hg x hxU).contDiffAt (hU.mem_nhds hxU)
  have hFAt : ContDiffAt ℝ ∞ F x := (hF x hxU).contDiffAt (hU.mem_nhds hxU)
  have hFD : fderiv ℝ F x = ContinuousLinearMap.id ℝ D := by
    rw [fderiv_comp x P.differentiableAt (hgAt.differentiableAt (by simp)),P.fderiv]
    ext v
    exact hP v
  have hStrict : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ D : D →L[ℝ] D) x := by
    have h := hFAt.hasStrictFDerivAt (by simp)
    rwa [hFD] at h
  let e := hStrict.toOpenPartialHomeomorph F
  let W := d.source ∩ d ⁻¹' (e.source ∩ U)
  have hW : IsOpen W :=
    d.continuousOn.isOpen_inter_preimage d.open_source (e.open_source.inter hU)
  have hpW : p ∈ W := ⟨hdp,hStrict.mem_toOpenPartialHomeomorph_source,hxU⟩
  refine ⟨W,hW,hpW,?_⟩
  intro y hy z hz heq
  apply d.injOn hy.1 hz.1
  apply e.injOn hy.2.1 hz.2.1
  change P (c (f (d.symm (d y)))) = P (c (f (d.symm (d z))))
  rw [d.left_inv hy.1,d.left_inv hz.1,heq]

end CannasHarness.NativeInjectiveDifferentialLocal
