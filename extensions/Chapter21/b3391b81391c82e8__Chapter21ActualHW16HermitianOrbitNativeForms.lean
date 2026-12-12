import CannasHarness.Chapter21ActualHW16HermitianOrbitNativeManifold

/-! The intrinsic signed trace form in the actual fixed-model Mathlib
charts, including the genuine derivative into the ambient Hermitian space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Manifold Topology
open Filter ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

def hw16OrbitNativeChartPotential (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) : (hw16LiftableOrbitVelocities ξ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ((hw16OrbitSelectedPatch ξ y).coordinateTracePotential (hw16OrbitNativeModelTransport ξ y x)).compContinuousLinearMap
     (hw16OrbitNativeModelTransport ξ y).toContinuousLinearMap

def hw16OrbitNativeChartTwoForm (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) : (hw16LiftableOrbitVelocities ξ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ((hw16OrbitSelectedPatch ξ y).coordinateTwoForm (hw16OrbitNativeModelTransport ξ y x)).compContinuousLinearMap
     (hw16OrbitNativeModelTransport ξ y).toContinuousLinearMap

theorem hw16OrbitNativeChartTwoForm_apply (ξ : H) (y : MulAction.orbit U ξ)
    (x v w : hw16LiftableOrbitVelocities ξ) :
    hw16OrbitNativeChartTwoForm ξ y x ![v,w] =
      (hw16OrbitSelectedPatch ξ y).coordinateTwoForm (hw16OrbitNativeModelTransport ξ y x)
        ![hw16OrbitNativeModelTransport ξ y v,hw16OrbitNativeModelTransport ξ y w] := by
  let L := hw16OrbitNativeModelTransport ξ y
  change (hw16OrbitSelectedPatch ξ y).coordinateTwoForm (L x)
      (fun i : Fin 2 => L (![v,w] i)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem hw16ExtDeriv_pullbackLinear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {form : F → F [⋀^Fin n]→L[ℝ] ℝ} (L : E →L[ℝ] F) {x : E}
    (h : DifferentiableAt ℝ form (L x)) :
    extDeriv (fun t => (form (L t)).compContinuousLinearMap L) x =
      (extDeriv form (L x)).compContinuousLinearMap L := by
  have hL : ContDiffAt ℝ ∞ (L : E → F) x := L.contDiff.contDiffAt
  simpa only [ContinuousLinearMap.fderiv] using
    extDeriv_pullback (x := x) h hL hw16Real_minSmoothness_two_le_infty

theorem hw16OrbitNativeChartTwoForm_exact (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (hw16OrbitNativeChart ξ y).target) :
    extDeriv (hw16OrbitNativeChartPotential ξ y) x = hw16OrbitNativeChartTwoForm ξ y x := by
  let P := hw16OrbitSelectedPatch ξ y
  let L := hw16OrbitNativeModelTransport ξ y
  have hx' := (hw16OrbitNativeChart_target_iff ξ y x).mp hx
  have hP := P.coordinateTracePotential_smooth.contDiffAt (P.coordinateDomain_open.mem_nhds hx')
  exact hw16ExtDeriv_pullbackLinear L.toContinuousLinearMap (hP.differentiableAt (by simp))

theorem hw16OrbitNativeChartTwoForm_smooth (ξ : H) (y : MulAction.orbit U ξ) :
    ContDiffOn ℝ ∞ (hw16OrbitNativeChartTwoForm ξ y) (hw16OrbitNativeChart ξ y).target := by
  let L := (hw16OrbitNativeModelTransport ξ y).toContinuousLinearMap
  let P := hw16OrbitSelectedPatch ξ y
  let A : hw16LiftableOrbitVelocities (y:H) → M := fun a => P.coordinateLift a
  let B : hw16LiftableOrbitVelocities ξ → M := A ∘ L
  let S := (hw16OrbitNativeChart ξ y).target
  have hS : IsOpen S := (hw16OrbitNativeChart ξ y).open_target
  have hA : ContDiffOn ℝ ∞ A P.coordinateDomain := P.coordinateLift_smooth
  have hB : ContDiffOn ℝ ∞ B S :=
    hA.comp L.contDiff.contDiffOn (fun x hx => (hw16OrbitNativeChart_target_iff ξ y x).mp hx)
  have he : Set.EqOn (hw16OrbitNativeChartPotential ξ y) (hw16TraceLiftPotential ξ B) S := by
    intro x hx
    apply ContinuousAlternatingMap.ext
    intro v
    have hd := (hA.contDiffAt (P.coordinateDomain_open.mem_nhds
      ((hw16OrbitNativeChart_target_iff ξ y x).mp hx))).differentiableAt (by simp)
    have hD : fderiv ℝ B x = (fderiv ℝ A (L x)).comp L :=
      (hd.hasFDerivAt.comp x L.hasFDerivAt).fderiv
    change hw16TraceLiftPotential ξ A (L x) (fun i => L (v i)) =
      hw16TraceLiftPotential ξ B x v
    rw [hw16TraceLiftPotential_apply,hw16TraceLiftPotential_apply,hD,ContinuousLinearMap.comp_apply]
    rfl
  apply (hw16TraceLiftPotential_d_smooth ξ hS hB).congr
  intro x hx
  have hh : hw16OrbitNativeChartPotential ξ y =ᶠ[𝓝 x] hw16TraceLiftPotential ξ B := by
    filter_upwards [hS.mem_nhds hx] with z hz
    exact he hz
  exact (hw16OrbitNativeChartTwoForm_exact ξ y x hx).symm.trans hh.extDeriv.self_of_nhds

theorem hw16OrbitNativeChartTwoForm_closed (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (hw16OrbitNativeChart ξ y).target) :
    extDeriv (hw16OrbitNativeChartTwoForm ξ y) x = 0 := by
  let P := hw16OrbitSelectedPatch ξ y
  let L := hw16OrbitNativeModelTransport ξ y
  have hx' := (hw16OrbitNativeChart_target_iff ξ y x).mp hx
  have hP := P.coordinateTwoForm_smooth.contDiffAt (P.coordinateDomain_open.mem_nhds hx')
  have h := hw16ExtDeriv_pullbackLinear L.toContinuousLinearMap (hP.differentiableAt (by simp))
  change extDeriv (hw16OrbitNativeChartTwoForm ξ y) x = _ at h
  rw [h]
  have hz := P.coordinateTwoForm_closed (L x) hx'
  change extDeriv P.coordinateTwoForm (L.toContinuousLinearMap x) = 0 at hz
  rw [hz]
  rfl

theorem hw16OrbitNativeChartTwoForm_nondegenerate (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (hw16OrbitNativeChart ξ y).target)
    (v : hw16LiftableOrbitVelocities ξ)
    (hv : ∀ w, hw16OrbitNativeChartTwoForm ξ y x ![v,w] = 0) : v = 0 := by
  let L := hw16OrbitNativeModelTransport ξ y
  let P := hw16OrbitSelectedPatch ξ y
  have hx' := (hw16OrbitNativeChart_target_iff ξ y x).mp hx
  apply L.injective
  rw [_root_.map_zero L]
  apply P.coordinateTwoForm_nondegenerate (L x) hx' (L v)
  intro w
  have h := hv (L.symm w)
  rw [hw16OrbitNativeChartTwoForm_apply] at h
  change P.coordinateTwoForm (L x) ![L v,L (L.symm w)] = 0 at h
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

def hw16OrbitNativeAmbientCoordinates (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) : H :=
  ((hw16OrbitNativeChart ξ y).symm x:H)

theorem hw16OrbitNativeAmbientCoordinates_hasFDerivAt (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (hw16OrbitNativeChart ξ y).target) :
    HasFDerivAt (hw16OrbitNativeAmbientCoordinates ξ y)
      ((fderiv ℝ (hw16OrbitSelectedPatch ξ y).coordinateMap (hw16OrbitNativeModelTransport ξ y x)).comp
        (hw16OrbitNativeModelTransport ξ y).toContinuousLinearMap) x := by
  let e := hw16OrbitNativeChart ξ y
  let P := hw16OrbitSelectedPatch ξ y
  let L := (hw16OrbitNativeModelTransport ξ y).toContinuousLinearMap
  have hx' := (hw16OrbitNativeChart_target_iff ξ y x).mp hx
  have hP := P.coordinateMap_smooth.contDiffAt (P.coordinateDomain_open.mem_nhds hx')
  have he : hw16OrbitNativeAmbientCoordinates ξ y =ᶠ[𝓝 x] P.coordinateMap ∘ L := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
    exact hw16OrbitNativeChart_symm_ambient ξ y z hz
  exact ((hP.differentiableAt (by simp)).hasFDerivAt.comp x L.hasFDerivAt).congr_of_eventuallyEq he

theorem hw16OrbitNativeAmbientCoordinates_tangent_mem (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (hw16OrbitNativeChart ξ y).target)
    (v : hw16LiftableOrbitVelocities ξ) :
    fderiv ℝ (hw16OrbitNativeAmbientCoordinates ξ y) x v ∈
      hw16LiftableOrbitVelocities ((hw16OrbitNativeChart ξ y).symm x:H) := by
  rw [hw16OrbitNativeChart_symm_ambient ξ y x hx,(hw16OrbitNativeAmbientCoordinates_hasFDerivAt ξ y x hx).fderiv]
  exact (hw16OrbitSelectedPatch ξ y).coordinate_derivative_mem _ ((hw16OrbitNativeChart_target_iff ξ y x).mp hx)
    (hw16OrbitNativeModelTransport ξ y v)

def hw16OrbitNativeChartTangent (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (hw16OrbitNativeChart ξ y).target) :
    hw16LiftableOrbitVelocities ξ →ₗ[ℝ]
      hw16LiftableOrbitVelocities ((hw16OrbitNativeChart ξ y).symm x:H) :=
  (fderiv ℝ (hw16OrbitNativeAmbientCoordinates ξ y) x).toLinearMap.codRestrict _
    (hw16OrbitNativeAmbientCoordinates_tangent_mem ξ y x hx)

theorem hw16OrbitNativeChartTangent_coe (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (hw16OrbitNativeChart ξ y).target)
    (v : hw16LiftableOrbitVelocities ξ) :
    (hw16OrbitNativeChartTangent ξ y x hx v:H) =
      ((hw16OrbitSelectedPatch ξ y).coordinateTangentMap (hw16OrbitNativeModelTransport ξ y x)
        ((hw16OrbitNativeChart_target_iff ξ y x).mp hx) (hw16OrbitNativeModelTransport ξ y v):H) :=
  DFunLike.congr_fun (hw16OrbitNativeAmbientCoordinates_hasFDerivAt ξ y x hx).fderiv v

theorem hw16OrbitNativeChartTangent_bijective (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (hw16OrbitNativeChart ξ y).target) :
    Function.Bijective (hw16OrbitNativeChartTangent ξ y x hx) := by
  let L := hw16OrbitNativeModelTransport ξ y
  let P := hw16OrbitSelectedPatch ξ y
  have hx' := (hw16OrbitNativeChart_target_iff ξ y x).mp hx
  let T := P.coordinateTangentMap (L x) hx'
  have hb := P.coordinateTangentMap_bijective (L x) hx'
  constructor
  · intro v w hvw
    apply L.injective
    apply hb.1
    apply Subtype.ext
    exact (hw16OrbitNativeChartTangent_coe ξ y x hx v).symm.trans
      ((congrArg Subtype.val hvw).trans (hw16OrbitNativeChartTangent_coe ξ y x hx w))
  · intro w
    let q : hw16LiftableOrbitVelocities (P.coordinateMap (L x)) :=
      ⟨(w:H),hw16OrbitNativeChart_symm_ambient ξ y x hx ▸ w.property⟩
    obtain ⟨u,hu⟩ := hb.2 q
    refine ⟨L.symm u,Subtype.ext ?_⟩
    have h := hw16OrbitNativeChartTangent_coe ξ y x hx (L.symm u)
    change (hw16OrbitNativeChartTangent ξ y x hx (L.symm u):H) =
      (T (L (L.symm u)):H) at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.trans (congrArg Subtype.val hu)

omit [DecidableEq ι] in
private theorem hw16NativeForm_tangentValue_congr {p q : H} (h : p = q)
    (v w : hw16LiftableOrbitVelocities p) (v' w' : hw16LiftableOrbitVelocities q)
    (hv : (v:H) = (v':H)) (hw : (w:H) = (w':H)) :
    hw16OrbitVelocityForm p v w = hw16OrbitVelocityForm q v' w' := by
  subst q
  rw [show v = v' from Subtype.ext hv,show w = w' from Subtype.ext hw]

theorem hw16OrbitNativeChartTwoForm_eq_intrinsic (ξ : H) (y : MulAction.orbit U ξ)
    (x : hw16LiftableOrbitVelocities ξ) (hx : x ∈ (hw16OrbitNativeChart ξ y).target)
    (v w : hw16LiftableOrbitVelocities ξ) :
    hw16OrbitNativeChartTwoForm ξ y x ![v,w] =
      hw16ActualHermitianOrbitTwoForm ξ ((hw16OrbitNativeChart ξ y).symm x)
        (hw16OrbitNativeChartTangent ξ y x hx v) (hw16OrbitNativeChartTangent ξ y x hx w) := by
  let P := hw16OrbitSelectedPatch ξ y
  let L := hw16OrbitNativeModelTransport ξ y
  have hx' := (hw16OrbitNativeChart_target_iff ξ y x).mp hx
  rw [hw16OrbitNativeChartTwoForm_apply,P.coordinateTwoForm_eq_orbit (L x) hx']
  change _ = hw16OrbitVelocityForm ((hw16OrbitNativeChart ξ y).symm x:H) _ _
  exact (hw16NativeForm_tangentValue_congr (hw16OrbitNativeChart_symm_ambient ξ y x hx) _ _ _ _
    (hw16OrbitNativeChartTangent_coe ξ y x hx v) (hw16OrbitNativeChartTangent_coe ξ y x hx w)).symm

#print axioms hw16OrbitNativeChartTwoForm_exact
#print axioms hw16OrbitNativeChartTwoForm_smooth
#print axioms hw16OrbitNativeChartTwoForm_closed
#print axioms hw16OrbitNativeChartTwoForm_nondegenerate
#print axioms hw16OrbitNativeAmbientCoordinates_hasFDerivAt
#print axioms hw16OrbitNativeChartTangent_bijective
#print axioms hw16OrbitNativeChartTwoForm_eq_intrinsic
end CannasHarness.Smooth.Ch21HW16
