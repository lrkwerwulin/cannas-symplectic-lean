import CannasHarness.Chapter26ActualSUTranslatedNormalManifold
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Smooth maps to the actual SU subgroup are exactly those whose literal
matrix readout is smooth, via the original translated normal charts.
No smooth group operation is assumed to obtain this criterion. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Set Function Filter Matrix IsManifold
open scoped Matrix.Norms.Operator ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "K" => ActualSU n
local notation "Mat" => Matrix n n ℂ
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,Mat)

def suTranslatedNormalForwardExtension (j : n) (g : G) (A : Mat) : K :=
  suIdentityChartForwardExtension j ((g⁻¹).val * A)

theorem suTranslatedNormalForwardExtension_contDiff (j : n) (g : G) :
    ContDiff ℝ ∞ (suTranslatedNormalForwardExtension j g) :=
  (suIdentityChartForwardExtension_contDiff j).comp (contDiff_const.mul contDiff_id)

theorem suTranslatedNormalForwardExtension_agrees (j : n) (g Q : G)
    (hQ : Q ∈ (suTranslatedNormalChart j g).source) :
    suTranslatedNormalForwardExtension j g Q.val = suTranslatedNormalChart j g Q := by
  rw [suTranslatedNormalChart_apply]
  exact (actualSUIdentityNormalChart_eq_extension j (g⁻¹*Q)
    ((suTranslatedNormalChart_source j g Q).mp hQ)).symm

theorem actualSU_matrix_inclusion_smooth (j : n) :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    ContMDiff IK IM ∞ (fun q : G => q.val) := by
  letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
  letI : IsManifold IK ∞ G := actualSUTranslatedNormalManifold j
  intro g
  let e := suTranslatedNormalChart j g
  have he : e ∈ maximalAtlas IK ∞ G := chart_mem_maximalAtlas g
  have hx : g ∈ e.source := (suTranslatedNormalChart_center j g).1
  have hchart : ContMDiffAt IK IK ∞ e g := contMDiffAt_of_mem_maximalAtlas he hx
  have hamb : ContDiffAt ℝ ∞ (fun X : K => (e.symm X).val) (e g) :=
    suTranslatedNormalChart_inverse_contDiffAt j g (e g) (e.map_source hx)
  apply (hamb.contMDiffAt.comp g hchart).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with Q hQ
  exact congrArg (fun P : G => P.val) (e.left_inv hQ).symm

section Corestriction

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {J : ModelWithCorners ℝ E H}

theorem actualSU_smooth_of_matrix_inclusion (j : n) {f : N → G} :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    ContMDiff J IM ∞ (fun x => (f x).val) → ContMDiff J IK ∞ f := by
  letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
  letI : IsManifold IK ∞ G := actualSUTranslatedNormalManifold j
  intro hf x
  let g := f x
  let e := suTranslatedNormalChart j g
  have he : e ∈ maximalAtlas IK ∞ G := chart_mem_maximalAtlas g
  have hx : f x ∈ e.source := (suTranslatedNormalChart_center j g).1
  have hc : ContinuousAt f x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).continuousAt
  have hU : {y | f y ∈ e.source} ∈ 𝓝 x :=
    hc.preimage_mem_nhds (e.open_source.mem_nhds hx)
  have hamb₀ : ContMDiffAt IM IK ∞ (suTranslatedNormalForwardExtension j g) (f x).val :=
    (suTranslatedNormalForwardExtension_contDiff j g).contDiffAt.contMDiffAt
  have hamb : ContMDiffAt J IK ∞ (fun y => suTranslatedNormalForwardExtension j g (f y).val) x :=
    ContMDiffAt.comp (f := fun y : N => (f y).val) (g := suTranslatedNormalForwardExtension j g)
      x hamb₀ (hf x)
  have hf' : ContMDiffAt J IK ∞ (fun y => e (f y)) x := by
    apply hamb.congr_of_eventuallyEq
    filter_upwards [hU] with y hy
    exact (suTranslatedNormalForwardExtension_agrees j g (f y) hy).symm
  have hg : ContMDiffAt IK IK ∞ e.symm (e (f x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
  apply (hg.comp x hf').congr_of_eventuallyEq
  filter_upwards [hU] with y hy
  exact (e.left_inv hy).symm

theorem actualSU_contMDiff_iff_matrix_inclusion (j : n) {f : N → G} :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    ContMDiff J IK ∞ f ↔ ContMDiff J IM ∞ (fun x => (f x).val) := by
  letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
  exact ⟨fun h => (actualSU_matrix_inclusion_smooth j).comp h,
    actualSU_smooth_of_matrix_inclusion j⟩

end Corestriction

#print axioms suTranslatedNormalForwardExtension_agrees
#print axioms suTranslatedNormalForwardExtension_contDiff
#print axioms actualSU_matrix_inclusion_smooth
#print axioms actualSU_contMDiff_iff_matrix_inclusion

end
end CannasHarness.Smooth.Ch26SpecialUnitary
