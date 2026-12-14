import CannasHarness.Chapter26ActualSOTranslatedCayleyManifold
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Smoothness into the exact SO group is equivalent to smoothness of the
actual ambient matrix readout, via the genuine Cayley coordinate retraction.
No smoothness of the group operations is used. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Set Function Filter Matrix IsManifold
open scoped Matrix.Norms.Operator ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSOTranslatedCayleyAtlas actualSOTranslatedCayleyManifold

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => ActualSO n
local notation "S" => ActualSkew n
local notation "Mat" => Matrix n n ℝ
local notation "IS" => 𝓘(ℝ,S)
local notation "IM" => 𝓘(ℝ,Mat)

/-- A local smooth ambient extension of the selected chart at the actual g. -/
def soCayleyAmbientExtension (g : G) (Q : Mat) : S :=
  soSkewProjection n (cayleyMinus ((g⁻¹).val*Q))

theorem soCayleyAmbientExtension_chart_agreement (g Q : G)
    (hQ : Q ∈ (soTranslatedCayleyChart g).source) :
    soCayleyAmbientExtension g Q.val = soTranslatedCayleyChart g Q := by
  have hm := (soTranslatedCayleyChart_source g Q).mp hQ
  have hp := soCayleyToSkew_val (g⁻¹*Q) hm
  rw [soTranslatedCayleyChart_apply,soCayleyAmbientExtension]
  change soSkewProjection n (cayleyMinus (g⁻¹*Q).val) = soCayleyToSkew (g⁻¹*Q)
  rw [← hp,soSkewProjection_fixes]

theorem soCayleyAmbientExtension_smooth_at_center (g : G) :
    ContDiffAt ℝ ∞ (soCayleyAmbientExtension g) g.val := by
  have h₁ : (g⁻¹).val*g.val = (1:Mat) := by
    change (g⁻¹*g).val = (1:Mat)
    rw [inv_mul_cancel]
    rfl
  have hd : IsUnit ((g⁻¹).val*g.val + 1).det := by
    rw [h₁]
    exact det_two_ones_unit
  have hmul : ContDiffAt ℝ ∞ (fun A : Mat => (g⁻¹).val*A) g.val :=
    contDiffAt_const.mul contDiffAt_id
  have hD : ContDiffAt ℝ ∞ (fun A : Mat => cayleyMinus ((g⁻¹).val*A)) g.val :=
    (cayleyMinus_ambient_smooth _ hd).comp (f := fun A : Mat => (g⁻¹).val*A) g.val hmul
  exact (soSkewProjection n).contDiff.contDiffAt.comp g.val hD

theorem actualSO_matrix_inclusion_smooth :
    ContMDiff IS IM ∞ (fun q : G => q.val) := by
  intro g
  let e := soTranslatedCayleyChart g
  have he : e ∈ maximalAtlas IS ∞ G := chart_mem_maximalAtlas g
  have hx : g ∈ e.source := soTranslatedCayleyChart_mem_center g
  have hchart : ContMDiffAt IS IS ∞ e g := contMDiffAt_of_mem_maximalAtlas he hx
  have hamb : ContDiffAt ℝ ∞ (fun A : S => (e.symm A).val) (e g) :=
    soTranslatedCayleyChart_ambient_parametrization_smooth g (e g) (e.map_source hx)
  apply (hamb.contMDiffAt.comp g hchart).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with Q hQ
  exact congrArg (fun P : G => P.val) (e.left_inv hQ).symm

section Corestriction

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {J : ModelWithCorners ℝ E H}

/-- Smooth corestriction into the actual SO subtype: use the ambient
Cayley extension, then the actual chart inverse on an open neighborhood. -/
theorem actualSO_smooth_of_matrix_inclusion {f : N → G}
    (hf : ContMDiff J IM ∞ (fun x => (f x).val)) :
    ContMDiff J IS ∞ f := by
  intro x
  let g := f x
  let e := soTranslatedCayleyChart g
  have he : e ∈ maximalAtlas IS ∞ G := chart_mem_maximalAtlas g
  have hx : f x ∈ e.source := soTranslatedCayleyChart_mem_center g
  have hc : ContinuousAt f x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).continuousAt
  have hU : {y | f y ∈ e.source} ∈ 𝓝 x :=
    hc.preimage_mem_nhds (e.open_source.mem_nhds hx)
  have hamb₀ : ContMDiffAt IM IS ∞ (soCayleyAmbientExtension g) (f x).val :=
    (soCayleyAmbientExtension_smooth_at_center g).contMDiffAt
  have hamb : ContMDiffAt J IS ∞ (fun y => soCayleyAmbientExtension g (f y).val) x :=
    ContMDiffAt.comp (f := fun y : N => (f y).val) (g := soCayleyAmbientExtension g) x hamb₀ (hf x)
  have hf' : ContMDiffAt J IS ∞ (fun y => e (f y)) x := by
    apply hamb.congr_of_eventuallyEq
    filter_upwards [hU] with y hy
    exact (soCayleyAmbientExtension_chart_agreement g (f y) hy).symm
  have hg : ContMDiffAt IS IS ∞ e.symm (e (f x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
  apply (hg.comp x hf').congr_of_eventuallyEq
  filter_upwards [hU] with y hy
  exact (e.left_inv hy).symm

theorem actualSO_contMDiff_iff_matrix_inclusion {f : N → G} :
    ContMDiff J IS ∞ f ↔ ContMDiff J IM ∞ (fun x => (f x).val) :=
  ⟨fun h => (actualSO_matrix_inclusion_smooth (n := n)).comp h,
    actualSO_smooth_of_matrix_inclusion⟩

end Corestriction

#print axioms soCayleyAmbientExtension_chart_agreement
#print axioms soCayleyAmbientExtension_smooth_at_center
#print axioms actualSO_matrix_inclusion_smooth
#print axioms actualSO_contMDiff_iff_matrix_inclusion

end
end CannasHarness.Smooth.Ch26Orthogonal
