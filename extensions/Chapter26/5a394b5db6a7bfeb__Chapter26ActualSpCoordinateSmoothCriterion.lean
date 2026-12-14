import CannasHarness.Chapter26ActualSpTranslatedCayleyManifold
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The genuine quaternionic Sp(n) with the translated Cayley atlas:
smoothness of maps into the original group is precisely smoothness of
their literal quaternionic matrix readout in four real coordinates. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Set Function Filter Matrix IsManifold Topology
open scoped Matrix Quaternion ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "V" => SpRealMatrixCoordinates n
local notation "c" => spRealCoordinateLin n
local notation "IK" => 𝓘(ℝ,K)
local notation "IV" => 𝓘(ℝ,V)

/-- The literal readout of the original group is smooth, using the
actual inverse parametrization in its selected Cayley chart. -/
theorem actualSp_coordinate_readout_smooth :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    ContMDiff IK IV ∞ (fun q : G => c q.val) := by
  letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
  letI : IsManifold IK ∞ G := actualSpTranslatedCayleyManifold n
  intro g
  let e := spTranslatedCayleyChart g
  have he : e ∈ maximalAtlas IK ∞ G := chart_mem_maximalAtlas g
  have hg : g ∈ e.source := (spTranslatedCayleyChart_center g).1
  have hchart : ContMDiffAt IK IK ∞ e g := contMDiffAt_of_mem_maximalAtlas he hg
  have hread : ContDiffAt ℝ ∞ (fun x : K => c (e.symm x).val) (e g) :=
    spTranslatedCayleyChart_inverse_smoothAt g (e g) (e.map_source hg)
  apply (hread.contMDiffAt.comp g hchart).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hg] with Q hQ
  exact congrArg (fun P : G => c P.val) (e.left_inv hQ).symm

section Corestriction

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {J : ModelWithCorners ℝ E H}

/-- Smooth coordinate readout implies smoothness into the actual subtype:
the true local forward extension agrees throughout a neighborhood with
the selected group chart. This requires no smooth group operations. -/
theorem actualSp_smooth_of_coordinate_readout {f : N → G} :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    ContMDiff J IV ∞ (fun x => c (f x).val) → ContMDiff J IK ∞ f := by
  letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
  letI : IsManifold IK ∞ G := actualSpTranslatedCayleyManifold n
  intro hf x
  let g := f x
  let e := spTranslatedCayleyChart g
  have he : e ∈ maximalAtlas IK ∞ G := chart_mem_maximalAtlas g
  have hx : f x ∈ e.source := (spTranslatedCayleyChart_center g).1
  have hc : ContinuousAt f x :=
    (spActualGroup_coordinate_isInducing (n := n)).continuousAt_iff.mpr (hf x).continuousAt
  have hU : {y | f y ∈ e.source} ∈ 𝓝 x :=
    hc.preimage_mem_nhds (e.open_source.mem_nhds hx)
  have hu : IsUnit ((g⁻¹*f x).val+1) := (spTranslatedCayleyChart_source g (f x)).mp hx
  have hforward : ContMDiffAt IV IK ∞ (spTranslatedCayleyForwardExtension g) (c (f x).val) :=
    (spTranslatedCayleyForwardExtension_smoothAt g (c (f x).val) (by
      rw [LinearEquiv.symm_apply_apply]
      exact hu)).contMDiffAt
  have hamb : ContMDiffAt J IK ∞ (fun y => spTranslatedCayleyForwardExtension g (c (f y).val)) x :=
    ContMDiffAt.comp (f := fun y : N => c (f y).val) (g := spTranslatedCayleyForwardExtension g)
      x hforward (hf x)
  have he_f : ContMDiffAt J IK ∞ (fun y => e (f y)) x := by
    apply hamb.congr_of_eventuallyEq
    filter_upwards [hU] with y hy
    exact spTranslatedCayleyChart_eq_extension g (f y) hy
  have hib : ContMDiffAt IK IK ∞ e.symm (e (f x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
  apply (hib.comp x he_f).congr_of_eventuallyEq
  filter_upwards [hU] with y hy
  exact (e.left_inv hy).symm

theorem actualSp_contMDiff_iff_coordinate_readout {f : N → G} :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    ContMDiff J IK ∞ f ↔ ContMDiff J IV ∞ (fun x => c (f x).val) := by
  letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
  exact ⟨fun h => (actualSp_coordinate_readout_smooth (n := n)).comp h,
    actualSp_smooth_of_coordinate_readout⟩

end Corestriction

#print axioms actualSp_coordinate_readout_smooth
#print axioms actualSp_smooth_of_coordinate_readout
#print axioms actualSp_contMDiff_iff_coordinate_readout

end
end CannasHarness.Smooth.Ch26CompactSymplectic
