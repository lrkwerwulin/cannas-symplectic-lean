import CannasHarness.Chapter21ActualRealMatrixAdjoint
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Cannas da Silva §21.2, PDF136, printed p.128 b002–b003.
The actual finite-dimensional real general linear group is a native
smooth Lie group in its open matrix coordinates. The original units
carrier, group operations and topology are unchanged.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Topology
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

noncomputable section

namespace CannasHarness.Chapter21ActualRealGLLieGroup

open CannasHarness.Chapter21ActualRealMatrixAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "I" => 𝓘(ℝ,M)

private theorem actualEmbedding : IsOpenEmbedding ((↑) : G → M) :=
  gl_matrix_open_embedding

/-- A single globally defined chart, on the original group, with image
the actual nonzero determinant matrices. -/
def glChart : OpenPartialHomeomorph G M :=
  (actualEmbedding (ι := ι)).toOpenPartialHomeomorph ((↑) : G → M)

theorem glChart_source : (glChart (ι := ι)).source = Set.univ :=
  (actualEmbedding (ι := ι)).toOpenPartialHomeomorph_source _

theorem glChart_target : (glChart (ι := ι)).target = {A : M | A.det ≠ 0} :=
  ((actualEmbedding (ι := ι)).toOpenPartialHomeomorph_target _).trans gl_matrix_range

theorem glChart_apply (g : G) : glChart g = (g : M) :=
  rfl

/-- Named rather than global, so this structure does not silently replace
another charted-space instance on the units carrier. -/
@[implicit_reducible]
def nativeGLChartedSpace : ChartedSpace M G :=
  (actualEmbedding (ι := ι)).singletonChartedSpace

attribute [local instance] nativeGLChartedSpace

theorem nativeGL_chartAt (g : G) : chartAt M g = glChart :=
  rfl

theorem nativeGL_isManifold : IsManifold I ∞ G :=
  (actualEmbedding (ι := ι)).isManifold_singleton

theorem nativeGL_hausdorff : T2Space G :=
  (actualEmbedding (ι := ι)).isEmbedding.t2Space

theorem nativeGL_secondCountable : SecondCountableTopology G := by
  letI : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  exact (actualEmbedding (ι := ι)).isEmbedding.secondCountableTopology

theorem nativeGL_smooth_inclusion : ContMDiff I I ∞ ((↑) : G → M) :=
  contMDiff_isOpenEmbedding (actualEmbedding (ι := ι))

theorem nativeGL_smooth_chart_inverse :
    ContMDiffOn I I ∞ (glChart (ι := ι)).symm {A : M | A.det ≠ 0} := by
  rw [← gl_matrix_range]
  exact contMDiffOn_isOpenEmbedding_symm (actualEmbedding (ι := ι))

private theorem ambientMul_smooth :
    ContMDiff ((I).prod I) I ∞ (fun p : M × M => p.1 * p.2) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_fst.mul contDiff_snd).contMDiff

/-- Joint smoothness uses the original unit product. -/
theorem nativeGL_smooth_mul :
    ContMDiff ((I).prod I) I ∞ (fun p : G × G => p.1 * p.2) := by
  apply ContMDiff.of_comp_isOpenEmbedding (actualEmbedding (ι := ι))
  have h : ContMDiff ((I).prod I) ((I).prod I) ∞
      (fun p : G × G => ((p.1 : M),(p.2 : M))) :=
    (nativeGL_smooth_inclusion.comp contMDiff_fst).prodMk
      (nativeGL_smooth_inclusion.comp contMDiff_snd)
  exact (ambientMul_smooth (ι := ι)).comp h

/-- The actual inverse in the group is the restriction of smooth
inversion in the complete normed matrix algebra at its units. -/
theorem nativeGL_smooth_inv : ContMDiff I I ∞ (fun g : G => g⁻¹) := by
  apply ContMDiff.of_comp_isOpenEmbedding (actualEmbedding (ι := ι))
  have h : ((↑) : G → M) ∘ (fun g : G => g⁻¹) =
      Ring.inverse ∘ ((↑) : G → M) := by
    funext g
    exact (Ring.inverse_unit g).symm
  rw [h]
  intro g
  exact (contDiffAt_ringInverse ℝ g).comp_contMDiffAt nativeGL_smooth_inclusion.contMDiffAt

/-- The literal real general linear group with the named, verified atlas. -/
theorem nativeGL_lieGroup : LieGroup I ∞ G := by
  letI : IsManifold I ∞ G := nativeGL_isManifold
  exact { contMDiff_mul := nativeGL_smooth_mul, contMDiff_inv := nativeGL_smooth_inv }

#print axioms glChart_target
#print axioms nativeGL_chartAt
#print axioms nativeGL_isManifold
#print axioms nativeGL_hausdorff
#print axioms nativeGL_secondCountable
#print axioms nativeGL_smooth_inclusion
#print axioms nativeGL_smooth_chart_inverse
#print axioms nativeGL_smooth_mul
#print axioms nativeGL_smooth_inv
#print axioms nativeGL_lieGroup

end CannasHarness.Chapter21ActualRealGLLieGroup
