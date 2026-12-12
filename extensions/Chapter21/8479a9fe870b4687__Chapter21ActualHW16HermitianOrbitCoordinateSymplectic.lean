import CannasHarness.Chapter21ActualHW16HermitianOrbitClosedForm

/-! The actual embedded coordinate charts carry smooth, closed,
nondegenerate real alternating two-forms matching the global pointwise
orbit tensor, not merely closed ambient extensions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open Filter ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

private theorem hw16Line_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  have hm := (hasDerivAt_id (0:ℝ)).smul_const v
  simpa only [id_eq,one_smul] using hm.const_add x

namespace Hw16OrbitClosedFormPatch


def coordinateDomain {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : Set (hw16LiftableOrbitVelocities η) :=
  (fun x : (hw16LiftableOrbitVelocities η) => (x,(0 : P.slice.normal))) ⁻¹' P.slice.chart.source

def coordinateMap {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) : H :=
  P.slice.chart (x,0)

def coordinateInverse {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (z : H) : (hw16LiftableOrbitVelocities η) :=
  (P.slice.chart.symm z).1

theorem coordinateDomain_open {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : IsOpen P.coordinateDomain :=
  P.slice.chart.open_source.preimage (continuous_id.prodMk continuous_const)

theorem coordinateDomain_zero {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : (0 : (hw16LiftableOrbitVelocities η)) ∈ P.coordinateDomain := by
  have h := P.slice.chart.map_target P.slice.base_mem
  rw [P.slice.chart_base] at h
  exact h

theorem coordinateMap_mem_target {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) (hx : x ∈ P.coordinateDomain) :
    P.coordinateMap x ∈ P.slice.chart.target := P.slice.chart.map_source hx

theorem coordinateMap_mem_orbit {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) (hx : x ∈ P.coordinateDomain) :
    P.coordinateMap x ∈ MulAction.orbit U ξ :=
  (P.straightens_fixed _ (P.coordinateMap_mem_target x hx)).2
    (congrArg Prod.snd (P.slice.chart.left_inv hx))

theorem coordinateMap_smooth {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : ContDiffOn ℝ ∞ P.coordinateMap P.coordinateDomain := by
  have hC : ContDiff ℝ ∞ (fun x : (hw16LiftableOrbitVelocities η) => (x,(0 : P.slice.normal))) :=
    contDiff_id.prodMk contDiff_const
  exact P.slice.chart_smooth.comp hC.contDiffOn (fun _ hx => hx)

theorem coordinateInverse_smooth {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) :
    ContDiffOn ℝ ∞ P.coordinateInverse P.slice.chart.target :=
  contDiff_fst.comp_contDiffOn P.slice.chart_inv_smooth

theorem coordinateInverse_map {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) (hx : x ∈ P.coordinateDomain) :
    P.coordinateInverse (P.coordinateMap x) = x :=
  congrArg Prod.fst (P.slice.chart.left_inv hx)

theorem coordinateMap_inverse {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (z : H) (hz : z ∈ P.slice.chart.target)
    (hO : z ∈ MulAction.orbit U ξ) : P.coordinateMap (P.coordinateInverse z) = z := by
  have hh := (P.straightens_fixed z hz).1 hO
  have he : (P.coordinateInverse z,(0 : P.slice.normal)) = P.slice.chart.symm z :=
    Prod.ext rfl hh.symm
  change P.slice.chart (P.coordinateInverse z,(0 : P.slice.normal)) = z
  rw [he]
  exact P.slice.chart.right_inv hz

theorem coordinate_derivative_mem {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) (hx : x ∈ P.coordinateDomain) (v : (hw16LiftableOrbitVelocities η)) :
    fderiv ℝ P.coordinateMap x v ∈ hw16LiftableOrbitVelocities (P.coordinateMap x) := by
  have hf := P.coordinateMap_smooth.contDiffAt (P.coordinateDomain_open.mem_nhds hx)
  have hn : DifferentiableAt ℝ P.coordinateMap x := hf.differentiableAt (by simp)
  have hLine := hw16Line_hasDerivAt_zero x v
  have hC := hn.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hB : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), x+t•v ∈ P.coordinateDomain := by
    apply hLine.continuousAt
    simpa only [zero_smul,add_zero] using P.coordinateDomain_open.mem_nhds hx
  have hO : MulAction.orbit U (P.coordinateMap x) = MulAction.orbit U ξ :=
    MulAction.orbit_eq_iff.mpr (P.coordinateMap_mem_orbit x hx)
  apply (hw16ActualHermitianOrbit_tangent_velocity_iff (P.coordinateMap x) _).2
  refine ⟨P.coordinateMap ∘ (fun t : ℝ => x+t•v),by simp only [Function.comp_apply,zero_smul,add_zero],hC,?_⟩
  exact hB.mono fun t ht => hO.symm ▸ P.coordinateMap_mem_orbit (x+t•v) ht

def coordinateTangentMap {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) (hx : x ∈ P.coordinateDomain) :
    (hw16LiftableOrbitVelocities η) →ₗ[ℝ] hw16LiftableOrbitVelocities (P.coordinateMap x) :=
  (fderiv ℝ P.coordinateMap x).toLinearMap.codRestrict
    (hw16LiftableOrbitVelocities (P.coordinateMap x)) (P.coordinate_derivative_mem x hx)

theorem coordinateTangentMap_bijective {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) (hx : x ∈ P.coordinateDomain) :
    Function.Bijective (P.coordinateTangentMap x hx) := by
  let y := P.coordinateMap x
  have hy := P.coordinateMap_mem_target x hx
  have hyO := P.coordinateMap_mem_orbit x hx
  have hF : DifferentiableAt ℝ P.coordinateMap x :=
    (P.coordinateMap_smooth.contDiffAt (P.coordinateDomain_open.mem_nhds hx)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ P.coordinateInverse y :=
    (P.coordinateInverse_smooth.contDiffAt (P.slice.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
  have ha : P.coordinateInverse y = x := P.coordinateInverse_map x hx
  have hI : P.coordinateInverse ∘ P.coordinateMap =ᶠ[𝓝 x] (id : (hw16LiftableOrbitVelocities η) → (hw16LiftableOrbitVelocities η)) :=
    by
      filter_upwards [P.coordinateDomain_open.mem_nhds hx] with z hz
      exact P.coordinateInverse_map z hz
  have hBack := ((hG.hasFDerivAt.comp x hF.hasFDerivAt).congr_of_eventuallyEq hI.symm).unique
    (hasFDerivAt_id x)
  constructor
  · intro v w hvw
    have he : fderiv ℝ P.coordinateMap x v = fderiv ℝ P.coordinateMap x w :=
      congrArg Subtype.val hvw
    have hV := DFunLike.congr_fun hBack v
    have hW := DFunLike.congr_fun hBack w
    change fderiv ℝ P.coordinateInverse y (fderiv ℝ P.coordinateMap x v) = v at hV
    change fderiv ℝ P.coordinateInverse y (fderiv ℝ P.coordinateMap x w) = w at hW
    rw [he,hW] at hV
    exact hV.symm
  · intro v
    let JG := fderiv ℝ P.coordinateInverse y
    obtain ⟨c,h0,hc,hco⟩ := (hw16ActualHermitianOrbit_tangent_velocity_iff y (v:H)).1 v.property
    have hO : MulAction.orbit U y = MulAction.orbit U ξ := MulAction.orbit_eq_iff.mpr hyO
    have hNear : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), c t ∈ P.slice.chart.target := by
      apply hc.continuousAt
      rw [h0]
      exact P.slice.chart.open_target.mem_nhds hy
    have hgc := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h0.symm
    have hg0 : x = (P.coordinateInverse ∘ c) 0 := by
      rw [Function.comp_apply,h0,ha]
    have hfgc := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hgc hg0
    have he : P.coordinateMap ∘ (P.coordinateInverse ∘ c) =ᶠ[𝓝 (0:ℝ)] c := by
      filter_upwards [hNear,hco] with t ht hto
      exact P.coordinateMap_inverse (c t) ht (hO ▸ hto)
    have hh := (hfgc.congr_of_eventuallyEq he.symm).unique hc
    exact ⟨JG (v:H),Subtype.ext hh⟩

def coordinateLift {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) : U := P.lift (P.coordinateMap x)

theorem coordinateLift_smooth {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : ContDiffOn ℝ ∞ (fun x => (P.coordinateLift x:M)) P.coordinateDomain :=
  P.lift_smooth.comp P.coordinateMap_smooth (fun x hx => P.coordinateMap_mem_target x hx)

def coordinateTracePotential {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : (hw16LiftableOrbitVelocities η) → (hw16LiftableOrbitVelocities η) [⋀^Fin 1]→L[ℝ] ℝ :=
  hw16TraceLiftPotential ξ (fun x => (P.coordinateLift x:M))

def coordinateTwoForm {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : (hw16LiftableOrbitVelocities η) → (hw16LiftableOrbitVelocities η) [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv P.coordinateTracePotential

theorem coordinateTracePotential_smooth {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : ContDiffOn ℝ ∞ P.coordinateTracePotential P.coordinateDomain :=
  hw16TraceLiftPotential_smooth ξ P.coordinateDomain_open P.coordinateLift_smooth

theorem coordinateTwoForm_smooth {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : ContDiffOn ℝ ∞ P.coordinateTwoForm P.coordinateDomain :=
  hw16TraceLiftPotential_d_smooth ξ P.coordinateDomain_open P.coordinateLift_smooth

theorem coordinateTwoForm_closed {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) : ∀ x ∈ P.coordinateDomain, extDeriv P.coordinateTwoForm x = 0 :=
  hw16TraceLiftPotential_d_closed ξ P.coordinateDomain_open P.coordinateLift_smooth

theorem coordinateTwoForm_eq_orbit {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) (hx : x ∈ P.coordinateDomain) (v w : (hw16LiftableOrbitVelocities η)) :
    P.coordinateTwoForm x ![v,w] =
      hw16OrbitVelocityForm (P.coordinateMap x) (P.coordinateTangentMap x hx v)
        (P.coordinateTangentMap x hx w) := by
  let y := P.coordinateMap x
  let A : H → M := fun z => P.lift z
  have hy := P.coordinateMap_mem_target x hx
  have hyO := P.coordinateMap_mem_orbit x hx
  have hA := P.lift_smooth.contDiffAt (P.slice.chart.open_target.mem_nhds hy)
  have hF := P.coordinateMap_smooth.contDiffAt (P.coordinateDomain_open.mem_nhds hx)
  have hB : ContDiffAt ℝ ∞ (A ∘ P.coordinateMap) x :=
    hA.comp x hF
  have hD : fderiv ℝ (A ∘ P.coordinateMap) x =
      (fderiv ℝ A y).comp (fderiv ℝ P.coordinateMap x) :=
    ((hA.differentiableAt (by simp)).hasFDerivAt.comp x (hF.differentiableAt (by simp)).hasFDerivAt).fderiv
  have he := P.local_twoForm_eq y hy hyO (P.coordinateTangentMap x hx v) (P.coordinateTangentMap x hx w)
  change extDeriv (hw16TraceLiftPotential ξ A) y ![fderiv ℝ P.coordinateMap x v,
    fderiv ℝ P.coordinateMap x w] = _ at he
  rw [hw16TraceLiftPotential_d_apply ξ hA] at he
  change extDeriv (hw16TraceLiftPotential ξ (A ∘ P.coordinateMap)) x ![v,w] = _
  rw [hw16TraceLiftPotential_d_apply ξ hB,hD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact he

theorem coordinateTwoForm_nondegenerate {ξ η : H} (P : Hw16OrbitClosedFormPatch ξ η) (x : (hw16LiftableOrbitVelocities η)) (hx : x ∈ P.coordinateDomain) (v : (hw16LiftableOrbitVelocities η))
    (hv : ∀ w : (hw16LiftableOrbitVelocities η), P.coordinateTwoForm x ![v,w] = 0) : v = 0 := by
  let L := P.coordinateTangentMap x hx
  have hb := P.coordinateTangentMap_bijective x hx
  apply hb.1
  have h0 : L v = 0 := by
    apply (hw16OrbitVelocityForm_nondegenerate (P.coordinateMap x)).1
    intro w
    obtain ⟨w',rfl⟩ := hb.2 w
    rw [←P.coordinateTwoForm_eq_orbit x hx v w']
    exact hv w'
  exact h0.trans (map_zero L).symm

end Hw16OrbitClosedFormPatch

#print axioms Hw16OrbitClosedFormPatch.coordinateTangentMap_bijective
#print axioms Hw16OrbitClosedFormPatch.coordinateTwoForm_smooth
#print axioms Hw16OrbitClosedFormPatch.coordinateTwoForm_closed
#print axioms Hw16OrbitClosedFormPatch.coordinateTwoForm_eq_orbit
#print axioms Hw16OrbitClosedFormPatch.coordinateTwoForm_nondegenerate
end CannasHarness.Smooth.Ch21HW16
