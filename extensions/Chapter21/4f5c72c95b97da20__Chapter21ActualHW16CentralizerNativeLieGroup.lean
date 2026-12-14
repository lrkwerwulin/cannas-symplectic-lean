import CannasHarness.Chapter21ActualHW16CentralizerNativeAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! The original stabilizer's operations are genuinely smooth on the
Cayley atlas. The matrix inclusion and exact ambient corestriction
criterion are proved for the literal subgroup, not postulated. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeStabilizer

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "S[" ξ "]" => (hw16HermitianStabilizer ξ : Type _)
local notation "K[" ξ "]" => (hw16HermitianStabilizerTangent ξ : Type _)
local notation "I[" ξ "]" => 𝓘(ℝ,K[ξ])
local notation "IM" => 𝓘(ℝ,Mat)

attribute [local instance] actualStabilizerAtlas actualStabilizerManifold
attribute [local instance] hw16MatrixContinuousStar

theorem actualStabilizerMatrix_embedding (ξ : H) :
    IsEmbedding (stabilizerMatrix : S[ξ] → Mat) :=
  ⟨stabilizerMatrix_inducing ξ,stabilizerMatrix_injective ξ⟩

theorem actualStabilizerMatrix_smooth (ξ : H) :
    ContMDiff I[ξ] IM ∞ (stabilizerMatrix : S[ξ] → Mat) := by
  intro A
  let e := stabilizerTranslatedCayley A
  have he : e ∈ maximalAtlas I[ξ] ∞ S[ξ] := chart_mem_maximalAtlas A
  have hA : A ∈ e.source := (stabilizerTranslatedCayley_center A).1
  have hc : ContMDiffAt I[ξ] I[ξ] ∞ e A :=
    contMDiffAt_of_mem_maximalAtlas he hA
  have hp := stabilizerTranslatedCayley_inverse_smoothAt A (e A) (e.map_source hA)
  apply (hp.contMDiffAt.comp A hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hA] with B hB
  exact congrArg (stabilizerMatrix : S[ξ] → Mat) (e.left_inv hB).symm

section Corestrict
variable {E H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  {J : ModelWithCorners ℝ E H'}

/-- Smoothness of every genuine stabilizer-valued map follows from
smoothness of its literal ambient matrix coordinates. -/
theorem actualStabilizer_smooth_of_matrix {ξ : H} {f : N → S[ξ]}
    (hf : ContMDiff J IM ∞ (stabilizerMatrix ∘ f)) : ContMDiff J I[ξ] ∞ f := by
  intro x
  let A := f x
  let e := stabilizerTranslatedCayley A
  have he : e ∈ maximalAtlas I[ξ] ∞ S[ξ] := chart_mem_maximalAtlas A
  have hA : A ∈ e.source := (stabilizerTranslatedCayley_center A).1
  have hc : ContinuousAt f x :=
    (stabilizerMatrix_inducing ξ).continuousAt_iff.mpr (hf x).continuousAt
  have hn : {y | f y ∈ e.source} ∈ 𝓝 x := hc.preimage_mem_nhds (e.open_source.mem_nhds hA)
  have hA' : IsUnit (stabilizerMatrix (A⁻¹*A)+1) :=
    (stabilizerTranslatedCayley_source A A).mp hA
  let F : Mat → K[ξ] := fun B => stabilizerCayleyAmbientRead ξ (stabilizerMatrix A⁻¹ * B)
  have hF : ContDiffAt ℝ ∞ F (stabilizerMatrix A) :=
    (stabilizerCayleyAmbientRead_smoothAt ξ _ hA').comp
      (f := fun B : Mat => stabilizerMatrix A⁻¹ * B) (stabilizerMatrix A)
    (contDiffAt_const.mul contDiffAt_id)
  have hx : ContMDiffAt J I[ξ] ∞ (e ∘ f) x := by
    apply (hF.contMDiffAt.comp x (hf x)).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact stabilizerTranslatedCayley_read A (f y) hy
  have hg := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hA)
  apply (hg.comp x hx).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  exact (e.left_inv hy).symm

end Corestrict

theorem actualStabilizer_mul_smooth (ξ : H) :
    ContMDiff ((I[ξ]).prod I[ξ]) I[ξ] ∞ (fun p : S[ξ] × S[ξ] => p.1*p.2) := by
  apply actualStabilizer_smooth_of_matrix
  change ContMDiff ((I[ξ]).prod I[ξ]) IM ∞ (fun p : S[ξ] × S[ξ] =>
    stabilizerMatrix p.1 * stabilizerMatrix p.2)
  have ha : ContMDiff ((I[ξ]).prod I[ξ]) IM ∞ (fun p : S[ξ] × S[ξ] => stabilizerMatrix p.1) :=
    (actualStabilizerMatrix_smooth ξ).comp contMDiff_fst
  have hb : ContMDiff ((I[ξ]).prod I[ξ]) IM ∞ (fun p : S[ξ] × S[ξ] => stabilizerMatrix p.2) :=
    (actualStabilizerMatrix_smooth ξ).comp contMDiff_snd
  have hm : ContMDiff 𝓘(ℝ,Mat × Mat) IM ∞ (fun p : Mat × Mat => p.1*p.2) :=
    contDiff_mul.contMDiff
  exact hm.comp (ha.prodMk_space hb)

theorem actualStabilizer_inv_smooth (ξ : H) :
    ContMDiff I[ξ] I[ξ] ∞ (fun A : S[ξ] => A⁻¹) := by
  apply actualStabilizer_smooth_of_matrix
  let L : Mat →L[ℝ] Mat := (starL' ℝ : Mat ≃L[ℝ] Mat).toContinuousLinearMap
  change ContMDiff I[ξ] IM ∞ (fun A : S[ξ] => L (stabilizerMatrix A))
  exact L.contDiff.contMDiff.comp (actualStabilizerMatrix_smooth ξ)

/-- Native LieGroup on exactly the stabilizer of the printed action. -/
theorem actualHermitianStabilizer_native_lieGroup (ξ : H) : LieGroup I[ξ] ∞ S[ξ] :=
  { toIsManifold := actualStabilizerManifold ξ
    contMDiff_mul := actualStabilizer_mul_smooth ξ
    contMDiff_inv := actualStabilizer_inv_smooth ξ }

#print axioms actualStabilizerMatrix_embedding
#print axioms actualStabilizerMatrix_smooth
#print axioms actualStabilizer_smooth_of_matrix
#print axioms actualHermitianStabilizer_native_lieGroup

end CannasHarness.Smooth.Ch21HW16.NativeStabilizer
