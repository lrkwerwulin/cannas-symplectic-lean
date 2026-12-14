import CannasHarness.Chapter26ActualUTranslatedNormalAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Actual smooth group laws of U(n) in the translated Gram charts:
matrix multiplication and conjugate transpose, not new operations
on a substitute real group. -/

namespace CannasHarness.Smooth.Ch26FullUnitary

open Set Function Filter Matrix IsManifold Ch26SpecialUnitary
open scoped Matrix.Norms.Operator ContDiff Manifold Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "Mat" => Matrix n n ℂ
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,Mat)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold

/-- The genuine inclusion of the original unitary matrices is smooth. -/
theorem actualU_matrix_inclusion_smooth : ContMDiff IK IM ∞ (fun q : G => q.val) := by
  intro g
  let e := uTranslatedNormalChart g
  have he : e ∈ maximalAtlas IK ∞ G := chart_mem_maximalAtlas g
  have hx : g ∈ e.source := (uTranslatedNormalChart_center g).1
  have hchart : ContMDiffAt IK IK ∞ e g := contMDiffAt_of_mem_maximalAtlas he hx
  have hamb := uTranslatedNormalChart_inverse_contDiffAt g (e g) (e.map_source hx)
  apply (hamb.contMDiffAt.comp g hchart).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with Q hQ
  exact congrArg (fun P : G => P.val) (e.left_inv hQ).symm

section Corestriction

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {J : ModelWithCorners ℝ E H}

/-- Ambient smoothness of the original matrix readout suffices, since
the true forward chart is the smooth ambient Gram extension. -/
theorem actualU_smooth_of_matrix_inclusion {f : N → G}
    (hf : ContMDiff J IM ∞ (fun x => (f x).val)) : ContMDiff J IK ∞ f := by
  intro x
  let g := f x
  let e := uTranslatedNormalChart g
  have he : e ∈ maximalAtlas IK ∞ G := chart_mem_maximalAtlas g
  have hx : f x ∈ e.source := (uTranslatedNormalChart_center g).1
  have hc : ContinuousAt f x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).continuousAt
  have hU : {y | f y ∈ e.source} ∈ 𝓝 x :=
    hc.preimage_mem_nhds (e.open_source.mem_nhds hx)
  let F : Mat → K := fun A => uIdentityForwardExtension ((g⁻¹).val * A)
  have hF : ContDiff ℝ ∞ F :=
    uIdentityForwardExtension_smooth.comp (contDiff_const.mul contDiff_id)
  have hamb₀ : ContMDiffAt IM IK ∞ F (f x).val := hF.contDiffAt.contMDiffAt
  have hamb : ContMDiffAt J IK ∞ (fun y => F (f y).val) x :=
    ContMDiffAt.comp (f := fun y : N => (f y).val) (g := F) x hamb₀ (hf x)
  have hf' : ContMDiffAt J IK ∞ (fun y => e (f y)) x := hamb
  have hg : ContMDiffAt IK IK ∞ e.symm (e (f x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
  apply (hg.comp x hf').congr_of_eventuallyEq
  filter_upwards [hU] with y hy
  exact (e.left_inv hy).symm

end Corestriction

theorem actualU_mul_matrix (g h : G) : (g*h).val = g.val*h.val := rfl
theorem actualU_inv_matrix (g : G) : (g⁻¹).val = g.valᴴ := rfl

theorem actualU_native_mul_smooth :
    ContMDiff ((IK).prod IK) IK ∞ (fun p : G × G => p.1*p.2) := by
  apply actualU_smooth_of_matrix_inclusion
  have ha : ContMDiff ((IK).prod IK) IM ∞ (fun p : G × G => p.1.val) :=
    actualU_matrix_inclusion_smooth.comp contMDiff_fst
  have hb : ContMDiff ((IK).prod IK) IM ∞ (fun p : G × G => p.2.val) :=
    actualU_matrix_inclusion_smooth.comp contMDiff_snd
  have hm : ContMDiff 𝓘(ℝ,Mat × Mat) IM ∞ (fun p : Mat × Mat => p.1*p.2) :=
    contDiff_mul.contMDiff
  exact hm.comp (ha.prodMk_space hb)

theorem actualU_native_inv_smooth : ContMDiff IK IK ∞ (fun q : G => q⁻¹) := by
  apply actualU_smooth_of_matrix_inclusion
  have hA : ContMDiff IM IM ∞ (fun A : Mat => Aᴴ) :=
    (suRealAdjointCLM (n:=n)).contDiff.contMDiff
  exact hA.comp actualU_matrix_inclusion_smooth

/-- The actual original matrix unitary group with its inherited topology
and chosen translated atlas is a native Mathlib Lie group. -/
theorem actualU_native_lieGroup : LieGroup IK ∞ G :=
  { toIsManifold := actualUTranslatedNormalManifold
    contMDiff_mul := actualU_native_mul_smooth
    contMDiff_inv := actualU_native_inv_smooth }

#print axioms actualU_matrix_inclusion_smooth
#print axioms actualU_smooth_of_matrix_inclusion
#print axioms actualU_native_mul_smooth
#print axioms actualU_native_inv_smooth
#print axioms actualU_native_lieGroup

end
end CannasHarness.Smooth.Ch26FullUnitary
