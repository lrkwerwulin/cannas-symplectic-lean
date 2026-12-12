import CannasHarness.Chapter24ActualHW18AxialActionCylinder
import CannasHarness.Chapter27ActualLocalPullbackSmooth
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! The genuine derivative of the J dt term on a true open chart
cylinder. Its ordered (time,space) component is minus dJ. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Bundle ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch27ActualPullback
namespace CannasHarness.Smooth.Ch24HW18

local instance axialClockExteriorFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "IZ" => 𝓘(ℝ,PendulumAxialCylinder)
local notation "Z" => PendulumAxialCylinder
local notation "clock" => ((1,0) : Z)
local notation "ZOne" => (Z [⋀^Fin 1]→L[ℝ] ℝ)
attribute [local instance] nativeModelPhaseIsManifold

theorem pendulumAxialCylinderClockScalar_smoothAt (p : Phase) (q : Z)
    (hq : q ∈ pendulumAxialCylinderDomain p) :
    ContDiffAt ℝ ∞ (nativeAngularMomentum ∘ pendulumAxialCylinderBase p) q := by
  have hJ : ContMDiff IP JR ∞ nativeAngularMomentum := by
    rw [pendulumPhaseModel_withCorners]
    exact nativeAngularMomentum_smooth
  have hB := (pendulumAxialCylinderBase_smoothOn p).contMDiffAt
    ((pendulumAxialCylinderDomain_open p).mem_nhds hq)
  exact (hJ.contMDiffAt.comp q hB).contDiffAt

theorem pendulumAxialCylinderClockForm_differentiableAt (p : Phase) (q : Z)
    (hq : q ∈ pendulumAxialCylinderDomain p) :
    DifferentiableAt ℝ (show Z → ZOne from pendulumAxialCylinderClockForm p) q := by
  let T : ZOne := scalarOneAlt Z (ContinuousLinearMap.fst ℝ ℝ PendulumPhaseModel)
  let A : ℝ →L[ℝ] ZOne := (ContinuousLinearMap.id ℝ ℝ).smulRight T
  have h := (pendulumAxialCylinderClockScalar_smoothAt p q hq).differentiableAt (by simp)
  have hA := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ZOne)
    (x := (nativeAngularMomentum ∘ pendulumAxialCylinderBase p) q) A
  exact (HasFDerivAt.comp (𝕜 := ℝ) (E := Z) (F := ℝ) (G := ZOne) q hA h.hasFDerivAt).differentiableAt

theorem pendulumAxialCylinderClockForm_extDeriv_eval (p : Phase) (q : Z)
    (hq : q ∈ pendulumAxialCylinderDomain p) (v : PendulumPhaseModel) :
    extDeriv (pendulumAxialCylinderClockForm p) q ![clock,(0,v)] =
      -(fderiv ℝ (nativeAngularMomentum ∘ pendulumAxialCylinderBase p) q (0,v)) := by
  let G := nativeAngularMomentum ∘ pendulumAxialCylinderBase p
  let T : ZOne := scalarOneAlt Z (ContinuousLinearMap.fst ℝ ℝ PendulumPhaseModel)
  let A : ℝ →L[ℝ] ZOne := (ContinuousLinearMap.id ℝ ℝ).smulRight T
  have h := (pendulumAxialCylinderClockScalar_smoothAt p q hq).differentiableAt (by simp)
  have hA := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ZOne) (x := G q) A
  have hD₀ := (HasFDerivAt.comp (𝕜 := ℝ) (E := Z) (F := ℝ) (G := ZOne)
    (f := G) (g := (A : ℝ → ZOne)) q hA h.hasFDerivAt).fderiv
  have hD : fderiv ℝ (show Z → ZOne from pendulumAxialCylinderClockForm p) q =
      A.comp (fderiv ℝ G q) := by
    change fderiv ℝ ((A : ℝ → ZOne) ∘ G) q = _
    exact hD₀
  rw [extDeriv,hD,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) (![clock,(0,v)] : Fin 2 → Z) = ![(0,v)] := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) (![clock,(0,v)] : Fin 2 → Z) = ![clock] := by
    funext i
    fin_cases i
    rfl
  rw [h0,h1]
  change (1 : ℤ) • (fderiv ℝ G q clock * 0) +
    (-1 : ℤ) • (fderiv ℝ G q (0,v)*1) = _
  simp [G]

theorem pendulumAxialCylinder_exterior_identity (p : Phase) (q : Z)
    (hq : q ∈ pendulumAxialCylinderDomain p) :
    extDeriv
      (Form.pullback (E := Z) (F := PendulumPhaseModel) (pendulumAxialCylinderAction p)
        nativeSphericalPendulumLiouville) q =
    extDeriv
      (Form.pullback (E := Z) (F := PendulumPhaseModel) (pendulumAxialCylinderBase p)
        nativeSphericalPendulumLiouville) q + extDeriv (pendulumAxialCylinderClockForm p) q := by
  let AF : Z → ZOne := Form.pullback (E := Z) (F := PendulumPhaseModel) (pendulumAxialCylinderAction p)
    nativeSphericalPendulumLiouville
  let AB : Z → ZOne := Form.pullback (E := Z) (F := PendulumPhaseModel) (pendulumAxialCylinderBase p)
    nativeSphericalPendulumLiouville
  let T : Z → ZOne := pendulumAxialCylinderClockForm p
  have hF : AF =ᶠ[𝓝 q] fun y => AB y+T y := by
    filter_upwards [(pendulumAxialCylinderDomain_open p).mem_nhds hq] with y hy
    exact pendulumAxialCylinder_pullback_liouville p y hy
  have hB : DifferentiableAt ℝ AB q :=
    (actual_local_pullback_contDiffAt nativeSphericalPendulumLiouville nativeSphericalPendulumLiouville_smooth
      (pendulumAxialCylinderBase p) (pendulumAxialCylinderDomain_open p)
      (pendulumAxialCylinderBase_smoothOn p) q hq).differentiableAt (by simp)
  exact hF.extDeriv_eq.trans (extDeriv_fun_add hB (pendulumAxialCylinderClockForm_differentiableAt p q hq))

#print axioms pendulumAxialCylinderClockScalar_smoothAt
#print axioms pendulumAxialCylinderClockForm_extDeriv_eval
#print axioms pendulumAxialCylinder_exterior_identity
end CannasHarness.Smooth.Ch24HW18
