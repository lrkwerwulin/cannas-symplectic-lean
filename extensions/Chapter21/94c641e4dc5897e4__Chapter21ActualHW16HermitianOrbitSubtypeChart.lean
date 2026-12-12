import CannasHarness.Chapter21ActualHW16HermitianOrbitCoordinateOverlap

/-! Interpret the verified geometric orbit charts as genuine native
open partial homeomorphisms on the orbit subtype, with its given topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

def hw16OrbitBasePoint (ξ : H) : MulAction.orbit U ξ :=
  ⟨ξ,MulAction.mem_orbit_self ξ⟩

def hw16OrbitPatchInverse {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (v : hw16LiftableOrbitVelocities η) : MulAction.orbit U ξ := by
  classical
  exact if h : v ∈ P.coordinateDomain then ⟨P.coordinateMap v,P.coordinateMap_mem_orbit v h⟩
    else hw16OrbitBasePoint ξ

theorem hw16OrbitPatchInverse_coe {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (v : hw16LiftableOrbitVelocities η) (hv : v ∈ P.coordinateDomain) :
    (hw16OrbitPatchInverse P v : H) = P.coordinateMap v := by
  unfold hw16OrbitPatchInverse
  rw [dif_pos hv]

theorem hw16OrbitPatchCoordinateInverse_mem {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (z : MulAction.orbit U ξ) (hz : (z:H) ∈ P.slice.chart.target) :
    P.coordinateInverse (z:H) ∈ P.coordinateDomain := by
  have h0 := (P.straightens_fixed (z:H) hz).1 z.property
  have h1 : (P.coordinateInverse (z:H),(0:P.slice.normal)) = P.slice.chart.symm (z:H) :=
    Prod.ext rfl h0.symm
  change (P.coordinateInverse (z:H),(0:P.slice.normal)) ∈ P.slice.chart.source
  rw [h1]
  exact P.slice.chart.map_target hz

def hw16OrbitPatchPartialHomeomorph {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) :
    OpenPartialHomeomorph (MulAction.orbit U ξ) (hw16LiftableOrbitVelocities η) where
  toPartialEquiv :=
    { toFun := fun z => P.coordinateInverse (z:H)
      invFun := hw16OrbitPatchInverse P
      source := (fun z : MulAction.orbit U ξ => (z:H)) ⁻¹' P.slice.chart.target
      target := P.coordinateDomain
      map_source' := fun z hz => hw16OrbitPatchCoordinateInverse_mem P z hz
      map_target' := by
        intro v hv
        change (hw16OrbitPatchInverse P v:H) ∈ P.slice.chart.target
        rw [hw16OrbitPatchInverse_coe P v hv]
        exact P.coordinateMap_mem_target v hv
      left_inv' := by
        intro z hz
        apply Subtype.ext
        rw [hw16OrbitPatchInverse_coe P _ (hw16OrbitPatchCoordinateInverse_mem P z hz)]
        exact P.coordinateMap_inverse (z:H) hz z.property
      right_inv' := by
        intro v hv
        rw [hw16OrbitPatchInverse_coe P _ hv]
        exact P.coordinateInverse_map v hv }
  open_source := P.slice.chart.open_target.preimage continuous_subtype_val
  open_target := P.coordinateDomain_open
  continuousOn_toFun :=
    P.coordinateInverse_smooth.continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hz => hz)
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply P.coordinateMap_smooth.continuousOn.congr
    exact fun v hv => hw16OrbitPatchInverse_coe P v hv

theorem hw16OrbitPatchPartialHomeomorph_source_iff {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (z : MulAction.orbit U ξ) :
    z ∈ (hw16OrbitPatchPartialHomeomorph P).source ↔ (z:H) ∈ P.slice.chart.target := Iff.rfl

theorem hw16OrbitPatchPartialHomeomorph_target {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) :
    (hw16OrbitPatchPartialHomeomorph P).target = P.coordinateDomain := rfl

theorem hw16OrbitPatchPartialHomeomorph_apply {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (z : MulAction.orbit U ξ) :
    hw16OrbitPatchPartialHomeomorph P z = P.coordinateInverse (z:H) := rfl

theorem hw16OrbitPatchPartialHomeomorph_symm_at {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (v : hw16LiftableOrbitVelocities η) (hv : v ∈ P.coordinateDomain) :
    ((hw16OrbitPatchPartialHomeomorph P).symm v:H) = P.coordinateMap v :=
  hw16OrbitPatchInverse_coe P v hv

#print axioms hw16OrbitPatchPartialHomeomorph
#print axioms hw16OrbitPatchPartialHomeomorph_symm_at
end CannasHarness.Smooth.Ch21HW16
