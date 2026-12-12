import CannasHarness.Chapter24ActualHW18VaryingMomentumAngular

/-! The genuine full canonical form in angular-height-momentum
coordinates. The dj term is the necessary datum for the original
angular velocity in Homework 18 (7). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousAlternatingMap
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
namespace CannasHarness.Smooth.Ch24HW18

local instance varyingCanonicalFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
attribute [local instance] nativeModelVaryingIsManifold nativeModelPhaseIsManifold

def includeVaryingCoordinates (p : PendulumVaryingCoordinates) : PendulumVaryingModel :=
  (includeAngular p.1,p.2)

theorem includeVaryingCoordinates_eq_extChart (p : PendulumVaryingCoordinates) :
    (extChartAt JF p : PendulumVaryingCoordinates → PendulumVaryingModel) = includeVaryingCoordinates := by
  funext x
  change (chartAt PendulumVaryingModel p) x = _
  change (((chartAt ℝ p.1.1) x.1.1,((chartAt ℝ p.1.2.1) x.1.2.1,
    (chartAt ℝ p.1.2.2) x.1.2.2)),(chartAt ℝ p.2) x.2) = _
  rw [chartAt_self_eq,chartAt_self_eq,chartAt_self_eq,TopologicalSpace.Opens.chartAt_eq,chartAt_self_eq]
  rfl

theorem includeVaryingCoordinates_smooth :
    ContMDiff JF JF ∞ includeVaryingCoordinates := by
  intro p
  rw [← includeVaryingCoordinates_eq_extChart p]
  exact contMDiffAt_extChartAt (I := JF)

theorem includeVaryingCoordinates_mfderiv (p : PendulumVaryingCoordinates) :
    mfderiv JF JF includeVaryingCoordinates p = ContinuousLinearMap.id ℝ PendulumVaryingModel := by
  rw [← includeVaryingCoordinates_eq_extChart p]
  exact mfderiv_extChartAt_self

private def varyingDA : PendulumVaryingModel →L[ℝ] PendulumAngularModel :=
  ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ
private def varyingDR : PendulumVaryingModel →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp varyingDA
private def varyingDTheta : PendulumVaryingModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp varyingDA
private def varyingDHeight : PendulumVaryingModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp varyingDR
private def varyingDCoheight : PendulumVaryingModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp varyingDR
private def varyingDMomentum : PendulumVaryingModel →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ PendulumAngularModel ℝ

def varyingModelLiouville :
    PendulumVaryingModel →L[ℝ] PendulumVaryingModel [⋀^Fin 1]→L[ℝ] ℝ :=
  (scalarOneAlt PendulumVaryingModel).comp
    (varyingDMomentum.smulRight varyingDTheta + varyingDCoheight.smulRight varyingDHeight)

theorem varyingModelLiouville_apply (p v : PendulumVaryingModel) :
    varyingModelLiouville p ![v] = p.2*v.1.1 + p.1.2.2*v.1.2.1 := rfl

theorem varyingModelLiouville_smooth :
    (show Form PendulumVaryingModel PendulumVaryingModel 1 from varyingModelLiouville).IsSmooth := by
  intro p
  rw [inChart_model]
  exact varyingModelLiouville.contDiff.contDiffOn

theorem varyingModelExterior_eval (p v w : PendulumVaryingModel) :
    Form.eval₂ (Form.exteriorDerivative (show Form PendulumVaryingModel PendulumVaryingModel 1 from
      varyingModelLiouville)) p v w =
       (v.2*w.1.1 + v.1.2.2*w.1.2.1) - (w.2*v.1.1 + w.1.2.2*v.1.2.1) := by
  let ev : (PendulumVaryingModel [⋀^Fin 2]→L[ℝ]ℝ) → ℝ := fun D => D ![v,w]
  have h := congrArg ev (exteriorDerivative_model (E := PendulumVaryingModel) varyingModelLiouville p)
  change Form.eval₂ (Form.exteriorDerivative (show Form PendulumVaryingModel PendulumVaryingModel 1 from
    varyingModelLiouville)) p v w = extDeriv varyingModelLiouville p ![v,w] at h
  rw [h,extDeriv,varyingModelLiouville.fderiv,alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have hv : Fin.removeNth (0 : Fin 2) (![v,w] : Fin 2 → PendulumVaryingModel) = ![w] := by
    funext i; fin_cases i; rfl
  have hw : Fin.removeNth (1 : Fin 2) (![v,w] : Fin 2 → PendulumVaryingModel) = ![v] := by
    funext i; fin_cases i; rfl
  rw [hv,hw,varyingModelLiouville_apply,varyingModelLiouville_apply]
  change (1 : ℤ) • (v.2*w.1.1 + v.1.2.2*w.1.2.1) +
    (-1 : ℤ) • (w.2*v.1.1 + w.1.2.2*v.1.2.1) = _
  simp [sub_eq_add_neg]
  ring

theorem varyingMomentumAngle_smooth_native (g : Circle) :
    ContMDiff JF IP ∞ (varyingMomentumAngle g) := by
  rw [pendulumPhaseModel_withCorners]
  exact varyingMomentumAngle_smooth g

theorem varyingMomentumAngle_pullback_liouville (g : Circle) :
    Form.pullback (E := PendulumVaryingModel) (F := PendulumPhaseModel)
      (varyingMomentumAngle g) nativeSphericalPendulumLiouville =
    Form.pullback (E := PendulumVaryingModel) (F := PendulumVaryingModel)
      includeVaryingCoordinates varyingModelLiouville := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let w : Fin 1 → PendulumVaryingModel := v
  let D : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP (varyingMomentumAngle g) p
  let D' : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF PhaseI (varyingMomentumAngle g) p
  have hD : D = D' := by unfold D D'; rw [pendulumPhaseModel_withCorners]
  have hP : nativePendulumTautological (varyingMomentumAngle g p) (D (w 0)) =
      p.2*(w 0).1.1 + p.1.2.2*(w 0).1.2.1 := by
    rw [hD]
    exact varyingMomentumAngle_pullback_tautological g p (w 0)
  let A : PendulumVaryingModel →L[ℝ] PendulumVaryingModel := mfderiv JF JF includeVaryingCoordinates p
  have hA : A = ContinuousLinearMap.id ℝ PendulumVaryingModel := includeVaryingCoordinates_mfderiv p
  have hI : (fun i => A (w i)) = ![w 0] := by
    rw [hA]
    funext i
    fin_cases i
    rfl
  change nativePendulumTautological (varyingMomentumAngle g p) (D (w 0)) =
    varyingModelLiouville (includeVaryingCoordinates p) (fun i => A (w i))
  rw [hP,hI]
  exact (varyingModelLiouville_apply (includeVaryingCoordinates p) (w 0)).symm

theorem varyingMomentumAngle_pullback_canonical (g : Circle) (p : PendulumVaryingCoordinates)
    (v w : PendulumVaryingModel) :
    Form.eval₂ nativeSphericalPendulumCanonical (varyingMomentumAngle g p)
      (mfderiv JF IP (varyingMomentumAngle g) p v)
      (mfderiv JF IP (varyingMomentumAngle g) p w) =
        v.1.1*w.2-w.1.1*v.2 + (v.1.2.1*w.1.2.2-w.1.2.1*v.1.2.2) := by
  let F := varyingMomentumAngle g
  have hF := exteriorDerivative_pullback_onOpen (varyingMomentumAngle g) isOpen_univ
    (varyingMomentumAngle_smooth_native g).contMDiffOn nativeSphericalPendulumLiouville
    nativeSphericalPendulumLiouville_smooth p (mem_univ p)
  have hA := exteriorDerivative_pullback_onOpen includeVaryingCoordinates isOpen_univ
    includeVaryingCoordinates_smooth.contMDiffOn varyingModelLiouville
    varyingModelLiouville_smooth p (mem_univ p)
  rw [varyingMomentumAngle_pullback_liouville g] at hF
  rw [hA,includeVaryingCoordinates_mfderiv] at hF
  have h := congrArg (fun L : PendulumVaryingModel [⋀^Fin 2]→L[ℝ] ℝ => L ![v,w]) hF
  let D : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
  have hVec : (fun i : Fin 2 => D ((![v,w] : Fin 2 → PendulumVaryingModel) i)) = ![D v,D w] := by
    funext i; fin_cases i <;> rfl
  change Form.eval₂ (Form.exteriorDerivative (show Form PendulumVaryingModel PendulumVaryingModel 1 from
    varyingModelLiouville)) (includeVaryingCoordinates p) v w =
      Form.exteriorDerivative nativeSphericalPendulumLiouville (F p)
        (fun i => D ((![v,w] : Fin 2 → PendulumVaryingModel) i)) at h
  rw [hVec,varyingModelExterior_eval] at h
  change -(Form.exteriorDerivative nativeSphericalPendulumLiouville (F p) ![D v,D w]) = _
  rw [← h]
  ring

#print axioms includeVaryingCoordinates_mfderiv
#print axioms varyingModelExterior_eval
#print axioms varyingMomentumAngle_pullback_liouville
#print axioms varyingMomentumAngle_pullback_canonical
end CannasHarness.Smooth.Ch24HW18
