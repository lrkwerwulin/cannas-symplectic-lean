import CannasHarness.Chapter21ActualHW16HermitianOrbitNativeForms
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-! Pullback compatibility in the exact native atlas and the smooth
subtype inclusion into the Hermitian matrix space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Manifold Topology
open Filter Set
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

theorem hw16OrbitNativeTransition_fderiv (ξ : H) (y z : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ)
    (hx : x ∈ ((hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)).source) :
    fderiv ℝ ((hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)) x =
      (hw16OrbitNativeModelTransport ξ z).symm.toContinuousLinearMap.comp
        ((fderiv ℝ ((hw16OrbitSelectedPatch ξ y).coordinateTransition (hw16OrbitSelectedPatch ξ z))
          (hw16OrbitNativeModelTransport ξ y x)).comp
            (hw16OrbitNativeModelTransport ξ y).toContinuousLinearMap) := by
  let E := (hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)
  let P := hw16OrbitSelectedPatch ξ y
  let Q := hw16OrbitSelectedPatch ξ z
  let L := (hw16OrbitNativeModelTransport ξ y).toContinuousLinearMap
  let R := (hw16OrbitNativeModelTransport ξ z).symm.toContinuousLinearMap
  let F := P.coordinateTransition Q
  have hd := hw16OrbitNativeTransition_source_mems ξ y z x hx
  have hF := (P.coordinateTransition_smoothAt Q (L x) hd.1 hd.2).differentiableAt (by simp)
  have h1 := R.hasFDerivAt.comp x (hF.hasFDerivAt.comp x L.hasFDerivAt)
  have he : (E : hw16LiftableOrbitVelocities ξ → hw16LiftableOrbitVelocities ξ) =ᶠ[𝓝 x] R ∘ F ∘ L := by
    filter_upwards [E.open_source.mem_nhds hx] with v hv
    exact hw16OrbitNativeTransition_apply_on_source ξ y z v hv
  exact (h1.congr_of_eventuallyEq he).fderiv

theorem hw16OrbitNativeTransition_preserves_twoForm (ξ : H) (y z : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ)
    (hx : x ∈ ((hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)).source)
    (v w : hw16LiftableOrbitVelocities ξ) :
    let e := (hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)
    hw16OrbitNativeChartTwoForm ξ z (e x) ![fderiv ℝ e x v,fderiv ℝ e x w] =
      hw16OrbitNativeChartTwoForm ξ y x ![v,w] := by
  let e := (hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)
  let P := hw16OrbitSelectedPatch ξ y
  let Q := hw16OrbitSelectedPatch ξ z
  let L := hw16OrbitNativeModelTransport ξ y
  let T := hw16OrbitNativeModelTransport ξ z
  let F := P.coordinateTransition Q
  have hd := hw16OrbitNativeTransition_source_mems ξ y z x hx
  have he : T (e x) = F (L x) := by
    rw [hw16OrbitNativeTransition_apply_on_source ξ y z x hx]
    exact T.apply_symm_apply _
  have hf (b : hw16LiftableOrbitVelocities ξ) :
      T (fderiv ℝ e x b) = fderiv ℝ F (L x) (L b) := by
    rw [hw16OrbitNativeTransition_fderiv ξ y z x hx]
    change T (T.symm (fderiv ℝ F (L x) (L b))) = _
    exact T.apply_symm_apply _
  change hw16OrbitNativeChartTwoForm ξ z (e x) ![fderiv ℝ e x v,fderiv ℝ e x w] =
    hw16OrbitNativeChartTwoForm ξ y x ![v,w]
  rw [hw16OrbitNativeChartTwoForm_apply,hw16OrbitNativeChartTwoForm_apply]
  change Q.coordinateTwoForm (T (e x)) ![T (fderiv ℝ e x v),T (fderiv ℝ e x w)] =
    P.coordinateTwoForm (L x) ![L v,L w]
  rw [he,hf v,hf w]
  exact P.coordinateTransition_preserves_twoForm Q (L x) hd.1 hd.2 (L v) (L w)

theorem hw16OrbitNativeAmbientCoordinates_smooth (ξ : H) (y : MulAction.orbit U ξ) :
    ContDiffOn ℝ ∞ (hw16OrbitNativeAmbientCoordinates ξ y) (hw16OrbitNativeChart ξ y).target := by
  let P := hw16OrbitSelectedPatch ξ y
  let L := (hw16OrbitNativeModelTransport ξ y).toContinuousLinearMap
  apply (P.coordinateMap_smooth.comp L.contDiff.contDiffOn
    (fun x hx => (hw16OrbitNativeChart_target_iff ξ y x).mp hx)).congr
  exact fun x hx => hw16OrbitNativeChart_symm_ambient ξ y x hx

theorem hw16OrbitNative_inclusion_isEmbedding (ξ : H) :
    Topology.IsEmbedding (fun y : MulAction.orbit U ξ => (y:H)) :=
  Topology.IsEmbedding.subtypeVal

theorem hw16OrbitNative_inclusion_contMDiff (ξ : H) :
    letI := hw16OrbitNativeChartedSpace ξ
    ContMDiff (𝓘(ℝ, hw16LiftableOrbitVelocities ξ)) (𝓘(ℝ, ↥H)) ∞
      (fun y : MulAction.orbit U ξ => (y:H)) := by
  letI := hw16OrbitNativeChartedSpace ξ
  letI := homework16_3_actual_orbit_isManifold ξ
  apply contMDiff_iff.mpr
  refine ⟨continuous_subtype_val,?_⟩
  intro y z
  have he : extChartAt (𝓘(ℝ, hw16LiftableOrbitVelocities ξ)) y =
      (hw16OrbitNativeChart ξ y).toPartialEquiv := by
    rw [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]
    rfl
  rw [he,extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_source,PartialEquiv.refl_coe,Function.comp_def,
    id_eq,Set.preimage_univ,Set.inter_univ]
  change ContDiffOn ℝ ∞ (hw16OrbitNativeAmbientCoordinates ξ y) (hw16OrbitNativeChart ξ y).target
  exact hw16OrbitNativeAmbientCoordinates_smooth ξ y

#print axioms hw16OrbitNativeTransition_fderiv
#print axioms hw16OrbitNativeTransition_preserves_twoForm
#print axioms hw16OrbitNative_inclusion_isEmbedding
#print axioms hw16OrbitNative_inclusion_contMDiff
end CannasHarness.Smooth.Ch21HW16
