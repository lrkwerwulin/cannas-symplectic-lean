import CannasHarness.Chapter21ActualHW16HermitianOrbitTangentTransport
import CannasHarness.Chapter21ActualHW16HermitianOrbitSubtypeChart
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! A genuine Mathlib smooth manifold on the actual compact Hermitian
unitary orbit subtype, with one fixed tangent model at the base point. -/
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

def hw16OrbitSelectedPatch (ξ : H) (y : MulAction.orbit U ξ) :
    Hw16OrbitClosedFormPatch ξ (y:H) :=
  Classical.choice (homework16_3_actual_orbit_locally_exact ξ (y:H) y.property)

def hw16OrbitSelectedUnitary (ξ : H) (y : MulAction.orbit U ξ) : U :=
  Classical.choose ((MulAction.mem_orbit_iff (γ := U)).mp y.property)

theorem hw16OrbitSelectedUnitary_maps (ξ : H) (y : MulAction.orbit U ξ) :
    hw16OrbitSelectedUnitary ξ y • ξ = (y:H) :=
  Classical.choose_spec ((MulAction.mem_orbit_iff (γ := U)).mp y.property)

def hw16OrbitNativeModelTransport (ξ : H) (y : MulAction.orbit U ξ) :
    hw16LiftableOrbitVelocities ξ ≃L[ℝ] hw16LiftableOrbitVelocities (y:H) :=
  hw16ActualOrbitTangent_linearEquiv (hw16OrbitSelectedUnitary ξ y) ξ (y:H)
    (hw16OrbitSelectedUnitary_maps ξ y)

def hw16OrbitNativeChart (ξ : H) (y : MulAction.orbit U ξ) :
    OpenPartialHomeomorph (MulAction.orbit U ξ) (hw16LiftableOrbitVelocities ξ) :=
  (hw16OrbitPatchPartialHomeomorph (hw16OrbitSelectedPatch ξ y)).transHomeomorph
    (hw16OrbitNativeModelTransport ξ y).symm.toHomeomorph

theorem hw16OrbitNativeChart_source_iff (ξ : H) (y z : MulAction.orbit U ξ) :
    z ∈ (hw16OrbitNativeChart ξ y).source ↔
      (z:H) ∈ (hw16OrbitSelectedPatch ξ y).slice.chart.target :=
  Iff.rfl

theorem hw16OrbitNativeChart_target_iff (ξ : H) (y : MulAction.orbit U ξ)
    (v : hw16LiftableOrbitVelocities ξ) :
    v ∈ (hw16OrbitNativeChart ξ y).target ↔
      hw16OrbitNativeModelTransport ξ y v ∈ (hw16OrbitSelectedPatch ξ y).coordinateDomain :=
  Iff.rfl

theorem hw16OrbitNativeChart_apply (ξ : H) (y z : MulAction.orbit U ξ) :
    hw16OrbitNativeChart ξ y z =
      (hw16OrbitNativeModelTransport ξ y).symm ((hw16OrbitSelectedPatch ξ y).coordinateInverse (z:H)) :=
  rfl

theorem hw16OrbitNativeChart_symm_ambient (ξ : H) (y : MulAction.orbit U ξ)
    (v : hw16LiftableOrbitVelocities ξ) (hv : v ∈ (hw16OrbitNativeChart ξ y).target) :
    ((hw16OrbitNativeChart ξ y).symm v:H) =
      (hw16OrbitSelectedPatch ξ y).coordinateMap (hw16OrbitNativeModelTransport ξ y v) :=
  hw16OrbitPatchPartialHomeomorph_symm_at (hw16OrbitSelectedPatch ξ y) _
    ((hw16OrbitNativeChart_target_iff ξ y v).mp hv)

theorem hw16OrbitNativeChart_source_self (ξ : H) (y : MulAction.orbit U ξ) :
    y ∈ (hw16OrbitNativeChart ξ y).source :=
  (hw16OrbitNativeChart_source_iff ξ y y).mpr (hw16OrbitSelectedPatch ξ y).slice.base_mem

theorem hw16OrbitNativeChart_self (ξ : H) (y : MulAction.orbit U ξ) :
    hw16OrbitNativeChart ξ y y = 0 := by
  rw [hw16OrbitNativeChart_apply]
  have h : (hw16OrbitSelectedPatch ξ y).coordinateInverse (y:H) = 0 := by
    change ((hw16OrbitSelectedPatch ξ y).slice.chart.symm (y:H)).1 = 0
    rw [(hw16OrbitSelectedPatch ξ y).slice.chart_base]
    rfl
  rw [h,map_zero]

/-- The genuine atlas on the original subtype, not another space isomorphic
only at the level of points. -/
@[implicit_reducible]
def hw16OrbitNativeChartedSpace (ξ : H) :
    ChartedSpace (hw16LiftableOrbitVelocities ξ) (MulAction.orbit U ξ) where
  atlas := Set.range (hw16OrbitNativeChart ξ)
  chartAt := hw16OrbitNativeChart ξ
  mem_chart_source := hw16OrbitNativeChart_source_self ξ
  chart_mem_atlas := fun y => ⟨y,rfl⟩

theorem hw16OrbitNativeTransition_source_mems (ξ : H) (y z : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ)
    (hx : x ∈ ((hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)).source) :
    hw16OrbitNativeModelTransport ξ y x ∈ (hw16OrbitSelectedPatch ξ y).coordinateDomain ∧
      (hw16OrbitSelectedPatch ξ y).coordinateMap (hw16OrbitNativeModelTransport ξ y x) ∈
        (hw16OrbitSelectedPatch ξ z).slice.chart.target := by
  rw [OpenPartialHomeomorph.trans_source] at hx
  refine ⟨(hw16OrbitNativeChart_target_iff ξ y x).mp hx.1,?_⟩
  rw [← hw16OrbitNativeChart_symm_ambient ξ y x hx.1]
  exact (hw16OrbitNativeChart_source_iff ξ z ((hw16OrbitNativeChart ξ y).symm x)).mp hx.2

theorem hw16OrbitNativeTransition_apply_on_source (ξ : H) (y z : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ)
    (hx : x ∈ ((hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)).source) :
    ((hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)) x =
      (hw16OrbitNativeModelTransport ξ z).symm
        ((hw16OrbitSelectedPatch ξ y).coordinateTransition (hw16OrbitSelectedPatch ξ z)
          (hw16OrbitNativeModelTransport ξ y x)) := by
  rw [OpenPartialHomeomorph.trans_source] at hx
  change hw16OrbitNativeChart ξ z ((hw16OrbitNativeChart ξ y).symm x) = _
  rw [hw16OrbitNativeChart_apply,hw16OrbitNativeChart_symm_ambient ξ y x hx.1]
  rfl

theorem hw16OrbitNativeTransition_smooth (ξ : H) (y z : MulAction.orbit U ξ) :
    ContDiffOn ℝ ∞ ((hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z))
      ((hw16OrbitNativeChart ξ y).symm.trans (hw16OrbitNativeChart ξ z)).source := by
  let e := hw16OrbitNativeChart ξ y
  let e' := hw16OrbitNativeChart ξ z
  let P := hw16OrbitSelectedPatch ξ y
  let Q := hw16OrbitSelectedPatch ξ z
  let L := hw16OrbitNativeModelTransport ξ y
  let T := hw16OrbitNativeModelTransport ξ z
  let S := (e.symm.trans e').source
  let F := (T.symm : hw16LiftableOrbitVelocities (z:H) → hw16LiftableOrbitVelocities ξ) ∘
    P.coordinateTransition Q ∘ (L : hw16LiftableOrbitVelocities ξ → hw16LiftableOrbitVelocities (y:H))
  change ContDiffOn ℝ ∞ (e.symm.trans e') S
  have hF : ContDiffOn ℝ ∞ F S := by
    intro x hx
    have hd := hw16OrbitNativeTransition_source_mems ξ y z x hx
    have hm := P.coordinateTransition_smoothAt Q (L x) hd.1 hd.2
    have hL : ContDiffAt ℝ ∞ (L : hw16LiftableOrbitVelocities ξ → hw16LiftableOrbitVelocities (y:H)) x :=
      L.toContinuousLinearMap.contDiff.contDiffAt
    have hT : ContDiff ℝ ∞
        (T.symm : hw16LiftableOrbitVelocities (z:H) → hw16LiftableOrbitVelocities ξ) :=
      T.symm.toContinuousLinearMap.contDiff
    exact (hT.contDiffAt.comp x (hm.comp x hL)).contDiffWithinAt
  apply hF.congr
  intro x hx
  exact hw16OrbitNativeTransition_apply_on_source ξ y z x hx

theorem homework16_3_actual_orbit_isManifold (ξ : H) :
    letI := hw16OrbitNativeChartedSpace ξ
    IsManifold (𝓘(ℝ, hw16LiftableOrbitVelocities ξ)) ∞ (MulAction.orbit U ξ) := by
  letI := hw16OrbitNativeChartedSpace ξ
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ Set.range (hw16OrbitNativeChart ξ) at he
  change e' ∈ Set.range (hw16OrbitNativeChart ξ) at he'
  obtain ⟨y,rfl⟩ := he
  obtain ⟨z,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    Set.preimage_id,Set.range_id,Set.inter_univ] using hw16OrbitNativeTransition_smooth ξ y z

theorem hw16OrbitNativeCompactSpace (ξ : H) : CompactSpace (MulAction.orbit U ξ) :=
  isCompact_iff_compactSpace.mp (hw16ActualHermitianOrbit_compact ξ)

#print axioms hw16OrbitNativeChartedSpace
#print axioms hw16OrbitNativeTransition_smooth
#print axioms homework16_3_actual_orbit_isManifold
#print axioms hw16OrbitNativeCompactSpace
end CannasHarness.Smooth.Ch21HW16
