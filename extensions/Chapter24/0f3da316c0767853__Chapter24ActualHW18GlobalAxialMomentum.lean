import CannasHarness.Chapter24ActualHW18AxialClockExterior
import CannasHarness.Chapter24ActualHW18RelativeEquilibriumDifferentials

/-! Positive sign of the original Hamiltonian axial generator on all
of the actual cotangent bundle, including both poles and zero momentum.
The actual cylinder argument does not use nonpolar phase coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
namespace CannasHarness.Smooth.Ch24HW18

local instance globalAxialMomentumFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "IZ" => 𝓘(ℝ,PendulumAxialCylinder)
local notation "Z" => PendulumAxialCylinder
local notation "PEM" => PendulumPhaseModel
local notation "clock" => ((1,0) : Z)
attribute [local instance] nativeModelPhaseIsManifold

theorem pendulumAxialCylinder_base_momentum_chain (p : Phase) (q : Z)
    (hq : q ∈ pendulumAxialCylinderDomain p) (u : Z) :
    fderiv ℝ (nativeAngularMomentum ∘ pendulumAxialCylinderBase p) q u =
      mfderiv IP JR nativeAngularMomentum (pendulumAxialCylinderBase p q)
        (mfderiv IZ IP (pendulumAxialCylinderBase p) q u) := by
  have hJ : ContMDiff IP JR ∞ nativeAngularMomentum := by
    rw [pendulumPhaseModel_withCorners]
    exact nativeAngularMomentum_smooth
  have hB := ((pendulumAxialCylinderBase_smoothOn p).contMDiffAt
    ((pendulumAxialCylinderDomain_open p).mem_nhds hq)).mdifferentiableAt (by simp)
  have hh := mfderiv_comp q (hJ.contMDiffAt.mdifferentiableAt (by simp)) hB
  rw [mfderiv_eq_fderiv] at hh
  exact congrArg (fun L : Z →L[ℝ] ℝ => L u) hh

set_option maxHeartbeats 1000000 in
theorem actualPendulumAxialGenerator_signed_momentum (p : Phase) (v : PEM) :
    Form.eval₂ nativeSphericalPendulumCanonical p (actualPendulumAxialGenerator p) v =
      mfderiv IP JR nativeAngularMomentum p v := by
  let c := chartAt PEM p
  let q : Z := (0,c p)
  let B := pendulumAxialCylinderBase p
  let A := pendulumAxialCylinderAction p
  let z : PEM := mfderiv IP IP c p v
  let DB : Z →L[ℝ] PEM := mfderiv IZ IP B q
  let DA : Z →L[ℝ] PEM := mfderiv IZ IP A q
  let one := nativeSphericalPendulumLiouville
  let dL : Phase → PEM [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative one
  have hp : p ∈ c.source := mem_chart_source PEM p
  have hq : q ∈ pendulumAxialCylinderDomain p := ⟨mem_univ _,c.map_source hp⟩
  have hB : B q = p := c.left_inv hp
  have hA : A q = p := (actualPendulumAxialOrbit_zero (B q)).trans hB
  have hBclk : DB clock = 0 := pendulumAxialCylinderBase_clock_zero p q hq
  have hBsp : DB (0,z) = v := by
    change mfderiv IZ IP (pendulumAxialCylinderBase p) q (0,z) = v
    rw [pendulumAxialCylinderBase_space p q hq]
    exact congrArg (fun L : PEM →L[ℝ] PEM => L v) ((mdifferentiable_chart (I := IP) p).symm_comp_deriv hp)
  have hAclk : DA clock = actualPendulumAxialGenerator p := by
    have h := pendulumAxialCylinderAction_clock p q hq
    change DA clock = mfderiv JR IP (actualPendulumAxialOrbit (B q)) 0 (1 : ℝ) at h
    rw [← actualPendulumAxialTimeTangent_eq_orbit_derivative] at h
    exact h.trans (congrArg actualPendulumAxialGenerator hB)
  have hAsp : DA (0,z) = v := by
    have h := pendulumAxialCylinderAction_space p q hq z
    change DA (0,z) = mfderiv IP IP (cotangentTurn (Circle.exp 0)) (B q) (DB (0,z)) at h
    rw [Circle.exp_zero,show (cotangentTurn 1 : Phase → Phase)=id from funext cotangentTurn_one,
      mfderiv_id] at h
    exact h.trans hBsp
  have hJ := pendulumAxialCylinder_base_momentum_chain p q hq (0,z)
  change fderiv ℝ (nativeAngularMomentum ∘ B) q (0,z) =
    mfderiv IP JR nativeAngularMomentum (B q) (DB (0,z)) at hJ
  rw [hB,hBsp] at hJ
  have hdA := exteriorDerivative_pullback_onOpen (E := Z) (F := PEM) A (pendulumAxialCylinderDomain_open p)
    (pendulumAxialCylinderAction_smoothOn p) one nativeSphericalPendulumLiouville_smooth q hq
  have hdB := exteriorDerivative_pullback_onOpen (E := Z) (F := PEM) B (pendulumAxialCylinderDomain_open p)
    (pendulumAxialCylinderBase_smoothOn p) one nativeSphericalPendulumLiouville_smooth q hq
  rw [exteriorDerivative_model] at hdA hdB
  have hD := pendulumAxialCylinder_exterior_identity p q hq
  rw [hdA,hdB] at hD
  have hV := congrArg (fun L : Z [⋀^Fin 2]→L[ℝ] ℝ => L ![clock,(0,z)]) hD
  change dL (A q) (DA ∘ ![clock,(0,z)]) =
    dL (B q) (DB ∘ ![clock,(0,z)]) + extDeriv (pendulumAxialCylinderClockForm p) q ![clock,(0,z)] at hV
  have hVec (D : Z →L[ℝ] PEM) : D ∘ (![clock,(0,z)] : Fin 2 → Z) = ![D clock,D (0,z)] := by
    funext i
    fin_cases i <;> rfl
  rw [hVec DA,hVec DB,hA,hB,hAclk,hAsp,hBclk,hBsp,
    pendulumAxialCylinderClockForm_extDeriv_eval p q hq z,hJ] at hV
  have hzero : dL p ![(0 : PEM),v] = 0 := (dL p).map_coord_zero 0 rfl
  change -(dL p ![actualPendulumAxialGenerator p,v]) = mfderiv IP JR nativeAngularMomentum p v
  linarith only [hV,hzero]

theorem actualPendulumAxialGenerator_is_momentumVector (p : Phase) :
    IsActualSphericalPendulumMomentumVector p (actualPendulumAxialGenerator p) := by
  refine ⟨?_,actualPendulumAxialGenerator_signed_momentum p⟩
  rw [pendulumPhaseModel_withCorners]
  exact nativeAngularMomentum_smooth.contMDiffAt.mdifferentiableAt (by simp)

#print axioms pendulumAxialCylinder_base_momentum_chain
#print axioms actualPendulumAxialGenerator_signed_momentum
#print axioms actualPendulumAxialGenerator_is_momentumVector
end CannasHarness.Smooth.Ch24HW18
