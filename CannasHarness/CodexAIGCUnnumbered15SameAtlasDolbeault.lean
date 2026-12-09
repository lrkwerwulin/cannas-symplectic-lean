import CannasHarness.CodexAIGCUnnumbered15ChartCR
import CannasHarness.CodexAIGCUnnumbered15HolomorphicRealSmooth
import CannasHarness.CodexAIGCUnnumbered15SmoothCR
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Cannas §15.2 p.88 (PDF96): same-atlas scalar Dolbeault zero condition
on finite-dimensional complex manifolds, under explicit J-compatibility. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth

variable {C X : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
  [FiniteDimensional ℂ C] [FiniteDimensional ℝ C]
  [TopologicalSpace X] [ChartedSpace C X]
  [IsManifold 𝓘(ℂ, C) ∞ X] [IsManifold 𝓘(ℝ, C) ∞ X]

private theorem mdiffAt_of_literalChartDiff
    {f : X → ℂ} {p : X}
    (h : DifferentiableAt ℂ (f ∘ (chartAt C p).symm) (chartAt C p p)) :
    MDifferentiableAt 𝓘(ℂ, C) 𝓘(ℂ, ℂ) f p := by
  apply (mdifferentiableAt_iff f p).mpr
  have hp : p ∈ (chartAt C p).source := mem_chart_source C p
  have hct : ContinuousAt (chartAt C p) p :=
    (chartAt C p).continuousAt hp
  have hcomp := h.continuousAt.comp hct
  refine ⟨hcomp.congr ?_, ?_⟩
  · filter_upwards [(chartAt C p).open_source.mem_nhds hp] with q hq
    exact congrArg f ((chartAt C p).left_inv hq)
  · have hid : (OpenPartialHomeomorph.refl ℂ : ℂ → ℂ) = id := rfl
    simpa only [writtenInExtChartAt, extChartAt_self_apply, extChartAt_coe,
      extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, Function.comp_id, Function.id_comp, chartAt_self_eq,
      hid]
      using h.differentiableWithinAt (s := (univ : Set C))

/-- All dimension dependence is through the finite-dimensional regularity
lemma; the two named smooth structures use the same ChartedSpace. -/
theorem contMDiff_complex_of_real_and_chartDifferentiable
    {f : X → ℂ}
    (hr : ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, ℂ) ∞ f)
    (hc : ∀ p : X, DifferentiableAt ℂ (f ∘ (chartAt C p).symm) (chartAt C p p)) :
    ContMDiff 𝓘(ℂ, C) 𝓘(ℂ, ℂ) ∞ f := by
  apply contMDiff_sameAtlas_iff_chart_contDiffAt.mpr
  intro p
  let c := chartAt C p
  have hh : c.MDifferentiable 𝓘(ℂ, C) 𝓘(ℂ, C) :=
    mdifferentiable_chart (I := 𝓘(ℂ, C)) p
  have hp : c p ∈ c.target := c.map_source (mem_chart_source C p)
  have hC (y : C) (hy : y ∈ c.target) :
      DifferentiableAt ℂ (f ∘ c.symm) y :=
    ((mdiffAt_of_literalChartDiff (hc (c.symm y))).comp y
      (hh.mdifferentiableAt_symm hy)).differentiableAt
  have hR : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target := by
    apply contMDiffOn_iff_contDiffOn.mp
    have hs : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, C) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    have ht : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, ℂ) ∞ f (univ : Set X) := hr.contMDiffOn
    exact ht.comp hs (mapsTo_univ _ _)
  have hCR (y : C) (hy : y ∈ c.target) (v : C) :
      fderiv ℝ (f ∘ c.symm) y (Complex.I • v) =
        Complex.I * fderiv ℝ (f ∘ c.symm) y v :=
    (chart_hasFDerivAt_complex_iff_CR ((hC y hy).restrictScalars ℝ).hasFDerivAt).mp
      (hC y hy) v
  exact (contDiffOn_complex_of_real_CR c.open_target hR hCR).contDiffAt
    (c.open_target.mem_nhds hp)

/-- The actual degree-zero operator on scalar zero-forms detects the actual
holomorphic predicate, in all finite dimensions and for a given compatible J.
This is still an equivalence of predicates, not of cohomology quotients. -/
theorem delBar_complexFunctionZeroForm_eq_zero_iff_holomorphic
    (J : AlmostComplexStructure C X) (f : X → ℂ)
    (hJ : ∀ (p : X) (u : TangentSpace 𝓘(ℝ, C) p),
      let de : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C p) p
      de (J.endomorphism p u) = Complex.I • de u) :
    (ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, ℂ) ∞ f ∧
      IsDelBar (r := 0) (s := 0) J (complexFunctionZeroForm f) 0) ↔
      ContMDiff 𝓘(ℂ, C) 𝓘(ℂ, ℂ) ∞ f := by
  constructor
  · rintro ⟨hr, hd⟩
    have hreal p := ((contMDiff_sameAtlas_iff_chart_contDiffAt.mp hr) p).differentiableAt
      (by simp)
    exact contMDiff_complex_of_real_and_chartDifferentiable hr
      ((delBar_complexFunctionZeroForm_eq_zero_iff_chartDifferentiable J f hreal hJ).mp hd)
  · intro hf
    exact ⟨holomorphic_contMDiff_real_sameAtlas hf,
      (delBar_complexFunctionZeroForm_eq_zero_iff_chartDifferentiable J f
        (holomorphic_realDifferentiableAt_sameAtlas hf) hJ).mpr
        (fun p => ((contMDiff_sameAtlas_iff_chart_contDiffAt.mp hf) p).differentiableAt (by simp))⟩

#print axioms contMDiff_complex_of_real_and_chartDifferentiable
#print axioms delBar_complexFunctionZeroForm_eq_zero_iff_holomorphic
end CannasHarness.Smooth
