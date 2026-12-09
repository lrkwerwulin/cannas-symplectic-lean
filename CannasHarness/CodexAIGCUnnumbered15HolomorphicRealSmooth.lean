import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Cannas §15.2 p.88 (PDF96), the real-smooth-domain implication for the
actual same-atlas model of the holomorphic functions in degree zero. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth
variable {C X : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
  [TopologicalSpace X] [ChartedSpace C X]

/-- The boundaryless manifold smoothness predicate is equivalent to smoothness
of the literal coordinate functions at the corresponding center points. -/
theorem contMDiff_sameAtlas_iff_chart_contDiffAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 C]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : X → F} {k : ℕ∞ω} :
    ContMDiff 𝓘(𝕜, C) 𝓘(𝕜, F) k f ↔
      ∀ p : X, ContDiffAt 𝕜 k (f ∘ (chartAt C p).symm) (chartAt C p p) := by
  constructor
  · intro h p
    have hp := contMDiffAt_iff_source.mp (h p)
    have hq : ContMDiffWithinAt 𝓘(𝕜, C) 𝓘(𝕜, F) k
        (f ∘ (chartAt C p).symm) univ (chartAt C p p) := by
      simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, range_id, Function.comp_id, Function.id_comp] using hp
    exact (contMDiffWithinAt_univ.mp hq).contDiffAt
  · intro h p
    apply contMDiffAt_iff_source.mpr
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, range_id, Function.comp_id, Function.id_comp] using
      (h p).contMDiffAt.contMDiffWithinAt (s := (univ : Set C))

/-- A holomorphic function in exactly the project’s global predicate
(complex `ContMDiff ... ∞`) is real `ContMDiff ... ∞` for that same atlas.
No analytic regularity upgrade or change of charts is assumed. -/
theorem holomorphic_contMDiff_real_sameAtlas {f : X → ℂ}
    (hf : ContMDiff 𝓘(ℂ, C) 𝓘(ℂ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, ℂ) ∞ f := by
  apply contMDiff_sameAtlas_iff_chart_contDiffAt.mpr
  intro p
  exact ((contMDiff_sameAtlas_iff_chart_contDiffAt.mp hf) p).restrict_scalars ℝ

/-- In particular, the local differentiability premise in the ChartCR
comparison discharges on its holomorphic side. -/
theorem holomorphic_realDifferentiableAt_sameAtlas {f : X → ℂ}
    (hf : ContMDiff 𝓘(ℂ, C) 𝓘(ℂ, ℂ) ∞ f) (p : X) :
    DifferentiableAt ℝ (f ∘ (chartAt C p).symm) (chartAt C p p) :=
  ((contMDiff_sameAtlas_iff_chart_contDiffAt.mp (holomorphic_contMDiff_real_sameAtlas hf)) p)
    |>.differentiableAt (by simp)

#print axioms contMDiff_sameAtlas_iff_chart_contDiffAt
#print axioms holomorphic_contMDiff_real_sameAtlas
#print axioms holomorphic_realDifferentiableAt_sameAtlas
end CannasHarness.Smooth
