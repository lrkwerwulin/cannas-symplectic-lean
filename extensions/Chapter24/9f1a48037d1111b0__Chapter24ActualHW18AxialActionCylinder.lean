import CannasHarness.Chapter24ActualHW18NativeAxialProjection

/-! Pulling the true Liouville form to the actual axial-action
cylinder gives the spatial Liouville form plus J dt on every genuine
cotangent chart, including those centered at either pole. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch24HW18

local instance axialActionCylinderFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
abbrev PendulumAxialCylinder := ℝ × PendulumPhaseModel
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "IZ" => 𝓘(ℝ,PendulumAxialCylinder)
local notation "clock" => ((1,0) : PendulumAxialCylinder)
attribute [local instance] nativeModelPhaseIsManifold

def pendulumAxialCylinderDomain (p : Phase) : Set PendulumAxialCylinder :=
  univ ×ˢ (chartAt PendulumPhaseModel p).target

theorem pendulumAxialCylinderDomain_open (p : Phase) :
    IsOpen (pendulumAxialCylinderDomain p) :=
  isOpen_univ.prod (chartAt PendulumPhaseModel p).open_target

def pendulumAxialCylinderBase (p : Phase) (q : PendulumAxialCylinder) : Phase :=
  (chartAt PendulumPhaseModel p).symm q.2

def pendulumAxialCylinderAction (p : Phase) (q : PendulumAxialCylinder) : Phase :=
  actualPendulumAxialOrbit (pendulumAxialCylinderBase p q) q.1

theorem pendulumAxialCylinderBase_smoothOn (p : Phase) :
    ContMDiffOn IZ IP ∞ (pendulumAxialCylinderBase p) (pendulumAxialCylinderDomain p) := by
  let c := chartAt PendulumPhaseModel p
  have hS : ContMDiff IZ IP ∞ (Prod.snd : PendulumAxialCylinder → PendulumPhaseModel) :=
    (ContinuousLinearMap.snd ℝ ℝ PendulumPhaseModel).contDiff.contMDiff
  exact (contMDiffOn_chart_symm (I := IP) (x := p)).comp hS.contMDiffOn (fun _ h => h.2)

set_option maxHeartbeats 400000 in
theorem pendulumAxialCylinderAction_smoothOn (p : Phase) :
    ContMDiffOn IZ IP ∞ (pendulumAxialCylinderAction p) (pendulumAxialCylinderDomain p) := by
  intro x hx
  let Q : PendulumAxialCylinder → ℝ × Phase := fun y => (y.1,pendulumAxialCylinderBase p y)
  let G : ℝ × Phase → Phase := fun y => actualPendulumAxialOrbit y.2 y.1
  have hh : ContDiff ℝ ∞ (Prod.fst : PendulumAxialCylinder → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ PendulumPhaseModel).contDiff
  have h1 : ContMDiffAt IZ JR ∞ (Prod.fst : PendulumAxialCylinder → ℝ) x := hh.contDiffAt.contMDiffAt
  have hB : ContMDiffAt IZ IP ∞ (pendulumAxialCylinderBase p) x :=
    (pendulumAxialCylinderBase_smoothOn p).contMDiffAt
      ((pendulumAxialCylinderDomain_open p).mem_nhds hx)
  have hQ : ContMDiffAt IZ ((JR).prod IP) ∞ Q x :=
    ContMDiffAt.prodMk (I := IZ) (I' := JR) (J' := IP) h1 hB
  have hG : ContMDiffAt ((JR).prod IP) IP ∞ G (Q x) :=
    actualPendulumAxialOrbit_joint_smooth.contMDiffAt
  change ContMDiffWithinAt IZ IP ∞ (G ∘ Q) (pendulumAxialCylinderDomain p) x
  exact (ContMDiffAt.comp (I := IZ) (I' := (JR).prod IP) (I'' := IP) x hG hQ).contMDiffWithinAt

theorem pendulumAxialCylinder_mfderiv_time (F : PendulumAxialCylinder → Phase) (q : PendulumAxialCylinder)
    (hF : MDifferentiableAt IZ IP F q) :
    mfderiv IZ IP F q clock = mfderiv JR IP (fun t : ℝ => F (t,q.2)) q.1 (1 : ℝ) := by
  let J : ℝ → PendulumAxialCylinder := fun t => (t,q.2)
  have hJ : HasMFDerivAt JR IZ J q.1 (ContinuousLinearMap.inl ℝ ℝ PendulumPhaseModel) :=
    (hasFDerivAt_prodMk_left q.1 q.2).hasMFDerivAt
  have h := mfderiv_comp (I := JR) (I' := IZ) (I'' := IP) q.1 (show MDifferentiableAt IZ IP F (J q.1) from hF) hJ.mdifferentiableAt
  rw [hJ.mfderiv] at h
  exact (congrArg (fun L : ℝ →L[ℝ] PendulumPhaseModel => L (1 : ℝ)) h).symm

theorem pendulumAxialCylinder_mfderiv_space (F : PendulumAxialCylinder → Phase) (q : PendulumAxialCylinder)
    (hF : MDifferentiableAt IZ IP F q) (v : PendulumPhaseModel) :
    mfderiv IZ IP F q (0,v) = mfderiv IP IP (fun x : PendulumPhaseModel => F (q.1,x)) q.2 v := by
  let J : PendulumPhaseModel → PendulumAxialCylinder := fun x => (q.1,x)
  have hJ : HasMFDerivAt IP IZ J q.2 (ContinuousLinearMap.inr ℝ ℝ PendulumPhaseModel) :=
    (hasFDerivAt_prodMk_right q.1 q.2).hasMFDerivAt
  have h := mfderiv_comp (I := IP) (I' := IZ) (I'' := IP) q.2 (show MDifferentiableAt IZ IP F (J q.2) from hF) hJ.mdifferentiableAt
  rw [hJ.mfderiv] at h
  exact (congrArg (fun L : PendulumPhaseModel →L[ℝ] PendulumPhaseModel => L v) h).symm

theorem pendulumAxialCylinderBase_clock_zero (p : Phase) (q : PendulumAxialCylinder)
    (hq : q ∈ pendulumAxialCylinderDomain p) :
    mfderiv IZ IP (pendulumAxialCylinderBase p) q clock = 0 := by
  have hB := ((pendulumAxialCylinderBase_smoothOn p).contMDiffAt
    ((pendulumAxialCylinderDomain_open p).mem_nhds hq)).mdifferentiableAt (by simp)
  rw [pendulumAxialCylinder_mfderiv_time _ q hB]
  rw [show (fun t : ℝ => pendulumAxialCylinderBase p (t,q.2)) =
    (fun _ : ℝ => pendulumAxialCylinderBase p q) from rfl,mfderiv_const]
  rfl

theorem pendulumAxialCylinderBase_space (p : Phase) (q : PendulumAxialCylinder)
    (hq : q ∈ pendulumAxialCylinderDomain p) (v : PendulumPhaseModel) :
    mfderiv IZ IP (pendulumAxialCylinderBase p) q (0,v) =
      mfderiv IP IP (chartAt PendulumPhaseModel p).symm q.2 v :=
  pendulumAxialCylinder_mfderiv_space _ q
    (((pendulumAxialCylinderBase_smoothOn p).contMDiffAt
      ((pendulumAxialCylinderDomain_open p).mem_nhds hq)).mdifferentiableAt (by simp)) v

theorem pendulumAxialCylinderAction_clock (p : Phase) (q : PendulumAxialCylinder)
    (hq : q ∈ pendulumAxialCylinderDomain p) :
    mfderiv IZ IP (pendulumAxialCylinderAction p) q clock =
      mfderiv JR IP (actualPendulumAxialOrbit (pendulumAxialCylinderBase p q)) q.1 (1 : ℝ) :=
  pendulumAxialCylinder_mfderiv_time _ q
    (((pendulumAxialCylinderAction_smoothOn p).contMDiffAt
      ((pendulumAxialCylinderDomain_open p).mem_nhds hq)).mdifferentiableAt (by simp))

theorem pendulumAxialCylinderAction_space (p : Phase) (q : PendulumAxialCylinder)
    (hq : q ∈ pendulumAxialCylinderDomain p) (v : PendulumPhaseModel) :
    mfderiv IZ IP (pendulumAxialCylinderAction p) q (0,v) =
      mfderiv IP IP (cotangentTurn (Circle.exp q.1)) (pendulumAxialCylinderBase p q)
        (mfderiv IZ IP (pendulumAxialCylinderBase p) q (0,v)) := by
  let c := chartAt PendulumPhaseModel p
  let F := pendulumAxialCylinderAction p
  let B := pendulumAxialCylinderBase p
  let G := cotangentTurn (Circle.exp q.1)
  have hF := ((pendulumAxialCylinderAction_smoothOn p).contMDiffAt
    ((pendulumAxialCylinderDomain_open p).mem_nhds hq)).mdifferentiableAt (by simp)
  have hS := pendulumAxialCylinder_mfderiv_space F q hF v
  have hEq : (fun x : PendulumPhaseModel => F (q.1,x)) = G ∘ c.symm := rfl
  have hSChart : ContMDiffOn IP IP ∞ c.symm c.target :=
    contMDiffOn_chart_symm (I := IP) (x := p)
  have hC : MDifferentiableAt IP IP c.symm q.2 :=
    (hSChart.contMDiffAt (c.open_target.mem_nhds hq.2)).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt IP IP G (c.symm q.2) :=
    (actualCotangentTurn_smooth (Circle.exp q.1)).contMDiffAt.mdifferentiableAt (by simp)
  rw [hEq] at hS
  have h := mfderiv_comp (I := IP) (I' := IP) (I'' := IP) q.2 hG hC
  have hv := congrArg (fun L : PendulumPhaseModel →L[ℝ] PendulumPhaseModel => L v) h
  change mfderiv IP IP (G ∘ c.symm) q.2 v =
    mfderiv IP IP G (B q) (mfderiv IP IP c.symm q.2 v) at hv
  rw [pendulumAxialCylinderBase_space p q hq v]
  exact hS.trans hv

def pendulumAxialCylinderClockForm (p : Phase) : Form PendulumAxialCylinder PendulumAxialCylinder 1 :=
  fun q => nativeAngularMomentum (pendulumAxialCylinderBase p q) •
    scalarOneAlt PendulumAxialCylinder (ContinuousLinearMap.fst ℝ ℝ PendulumPhaseModel)

theorem pendulumAxialCylinder_pullback_liouville (p : Phase) (q : PendulumAxialCylinder)
    (hq : q ∈ pendulumAxialCylinderDomain p) :
    (show PendulumAxialCylinder [⋀^Fin 1]→L[ℝ] ℝ from
      Form.pullback (E := PendulumAxialCylinder) (F := PendulumPhaseModel)
        (pendulumAxialCylinderAction p) nativeSphericalPendulumLiouville q) =
    (Form.pullback (E := PendulumAxialCylinder) (F := PendulumPhaseModel)
      (pendulumAxialCylinderBase p) nativeSphericalPendulumLiouville q) + pendulumAxialCylinderClockForm p q := by
  let F := pendulumAxialCylinderAction p
  let B := pendulumAxialCylinderBase p
  let A : PendulumAxialCylinder →L[ℝ] ℝ :=
    (nativePendulumTautological (F q)).comp (mfderiv IZ IP F q)
  let C : PendulumAxialCylinder →L[ℝ] ℝ :=
    (nativePendulumTautological (B q)).comp (mfderiv IZ IP B q)
  have htA : A clock = nativeAngularMomentum (B q) := by
    change nativePendulumTautological (F q) (mfderiv IZ IP F q clock) = _
    rw [pendulumAxialCylinderAction_clock p q hq]
    exact actualPendulumAxialOrbit_tautological_time (B q) q.1
  have htC : C clock = 0 := by
    change nativePendulumTautological (B q) (mfderiv IZ IP B q clock) = _
    rw [pendulumAxialCylinderBase_clock_zero p q hq,_root_.map_zero]
  have hs (v : PendulumPhaseModel) : A (0,v) = C (0,v) := by
    change nativePendulumTautological (F q) (mfderiv IZ IP F q (0,v)) =
      nativePendulumTautological (B q) (mfderiv IZ IP B q (0,v))
    rw [pendulumAxialCylinderAction_space p q hq v]
    exact actualCotangentTurn_tautological (Circle.exp q.1) (B q) (mfderiv IZ IP B q (0,v))
  apply ContinuousAlternatingMap.ext
  intro v
  let u := v 0
  change A u = C u + nativeAngularMomentum (B q)*u.1
  have hU : u = u.1 • clock + (0,u.2) := by
    exact Prod.ext (by simp) (by simp)
  have hL (L : PendulumAxialCylinder →L[ℝ] ℝ) :
      L u = u.1 * L clock + L (0,u.2) := by
    conv_lhs => rw [hU]
    rw [map_add,map_smul]
    rfl
  rw [hL A,hL C,htA,htC,hs]
  ring

#print axioms pendulumAxialCylinderAction_smoothOn
#print axioms pendulumAxialCylinder_mfderiv_time
#print axioms pendulumAxialCylinder_mfderiv_space
#print axioms pendulumAxialCylinderAction_space
#print axioms pendulumAxialCylinder_pullback_liouville
end CannasHarness.Smooth.Ch24HW18
