import CannasHarness.Chapter24ActualHW18PrintedPolarPhaseChart
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The explicit native Jacobian of the spherical cotangent coordinates.
It is invertible on the whole open colatitude strip. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap
open CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasHarness.Smooth.Ch24HW18

local instance polarJacobianFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

private def pDA : PendulumVaryingModel →L[ℝ] PendulumAngularModel :=
  ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ
private def pDR : PendulumVaryingModel →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp pDA
private def pDTheta : PendulumVaryingModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp pDA
private def pDPhi : PendulumVaryingModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp pDR
private def pDEta : PendulumVaryingModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp pDR
private def pDXi : PendulumVaryingModel →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ PendulumAngularModel ℝ

def printedPolarHeightFlat (x : PendulumVaryingModel) : PendulumVaryingModel :=
  ((x.1.1,(Real.cos x.1.2.1,-x.1.2.2/Real.sin x.1.2.1)),x.2)

def printedPolarHeightJacobian (x : PendulumVaryingModel) :
    PendulumVaryingModel →L[ℝ] PendulumVaryingModel :=
  let s := Real.sin x.1.2.1
  let c := Real.cos x.1.2.1
  (pDTheta.prod ((-s • pDPhi).prod
    ((x.1.2.2*c/s^2) • pDPhi+(-s⁻¹) • pDEta))).prod pDXi

theorem printedPolarHeightJacobian_eval (x v : PendulumVaryingModel) :
    printedPolarHeightJacobian x v =
      ((v.1.1,(-Real.sin x.1.2.1 * v.1.2.1,
        x.1.2.2*Real.cos x.1.2.1/(Real.sin x.1.2.1)^2*v.1.2.1-v.1.2.2/Real.sin x.1.2.1)),v.2) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change (x.1.2.2*Real.cos x.1.2.1/(Real.sin x.1.2.1)^2)*v.1.2.1+
          (-(Real.sin x.1.2.1)⁻¹)*v.1.2.2 = _
        rw [div_eq_mul_inv v.1.2.2]
        ring
  · rfl

theorem printedPolarHeightFlat_hasFDerivAt (x : PendulumVaryingModel) (hs : Real.sin x.1.2.1 ≠ 0) :
    HasFDerivAt printedPolarHeightFlat (printedPolarHeightJacobian x) x := by
  let s := Real.sin x.1.2.1
  let c := Real.cos x.1.2.1
  have hF := pDPhi.hasFDerivAt (x := x)
  have hz := (Real.hasDerivAt_cos x.1.2.1).hasFDerivAt.comp x hF
  have hz' : HasFDerivAt (fun y : PendulumVaryingModel => Real.cos y.1.2.1) (-s • pDPhi) x := by
    refine hz.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    change pDPhi v * (-s) = (-s)*pDPhi v
    ring
  have hS := (Real.hasDerivAt_sin x.1.2.1).hasFDerivAt.comp x hF
  have hi := (hasDerivAt_inv hs).hasFDerivAt.comp x hS
  have hη := (pDEta.hasFDerivAt (x := x)).neg
  have hk := hη.mul hi
  have hk' : HasFDerivAt (fun y : PendulumVaryingModel => -y.1.2.2/Real.sin y.1.2.1)
      (((x.1.2.2*c/s^2) • pDPhi)+(-s⁻¹) • pDEta) x := by
    have he : (fun y : PendulumVaryingModel => -y.1.2.2/Real.sin y.1.2.1) =
      (fun y : PendulumVaryingModel => -(pDEta y)*(Real.sin (pDPhi y))⁻¹) := by
      funext y
      rfl
    rw [he]
    refine hk.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    change (-x.1.2.2)*(v.1.2.1*c*(-(s^2)⁻¹))+s⁻¹*(-v.1.2.2) =
      (x.1.2.2*c/s^2)*v.1.2.1+(-s⁻¹)*v.1.2.2
    rw [div_eq_mul_inv]
    ring
  exact ((pDTheta.hasFDerivAt.prodMk (hz'.prodMk hk')).prodMk pDXi.hasFDerivAt)

theorem printedPhaseToVarying_mfderiv (p : PendulumPrintedPhaseCoordinates) :
    mfderiv JF JF printedPhaseToVarying p =
      printedPolarHeightJacobian (includePrintedPhaseCoordinates p) := by
  let T := printedPhaseToVarying
  let inc := includePrintedPhaseCoordinates
  let b := includeVaryingCoordinates
  have hb : MDifferentiableAt JF JF b (T p) :=
    includeVaryingCoordinates_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hT : MDifferentiableAt JF JF T p := printedPhaseToVarying_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hI : MDifferentiableAt JF JF inc p :=
    includePrintedPhaseCoordinates_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp p hb hT
  have he : b ∘ T = printedPolarHeightFlat ∘ inc := rfl
  have hf := (printedPolarHeightFlat_hasFDerivAt (inc p)
    (pendulumInclination_sin_pos p.1.2.1).ne').hasMFDerivAt
  have h' := mfderiv_comp p hf.mdifferentiableAt hI
  rw [he,h',includeVaryingCoordinates_mfderiv,includePrintedPhaseCoordinates_mfderiv,
    hf.mfderiv] at h
  change (printedPolarHeightJacobian (inc p)).comp (ContinuousLinearMap.id ℝ PendulumVaryingModel) =
    (ContinuousLinearMap.id ℝ PendulumVaryingModel).comp
      (show PendulumVaryingModel →L[ℝ] PendulumVaryingModel from mfderiv JF JF T p) at h
  rw [ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id] at h
  exact h.symm

theorem printedPolarHeightJacobian_bijective (x : PendulumVaryingModel) (hs : Real.sin x.1.2.1 ≠ 0) :
    Bijective (printedPolarHeightJacobian x) := by
  let s := Real.sin x.1.2.1
  let A := x.1.2.2*Real.cos x.1.2.1/s^2
  constructor
  · intro v w h
    rw [printedPolarHeightJacobian_eval,printedPolarHeightJacobian_eval] at h
    have hθ := congrArg (fun z : PendulumVaryingModel => z.1.1) h
    have hξ := congrArg (fun z : PendulumVaryingModel => z.2) h
    change v.1.1 = w.1.1 at hθ
    change v.2 = w.2 at hξ
    have hφ := congrArg (fun z : PendulumVaryingModel => z.1.2.1) h
    change -s*v.1.2.1 = -s*w.1.2.1 at hφ
    have hv := mul_left_cancel₀ (neg_ne_zero.mpr hs) hφ
    have hη := congrArg (fun z : PendulumVaryingModel => z.1.2.2) h
    change A*v.1.2.1-v.1.2.2/s = A*w.1.2.1-w.1.2.2/s at hη
    rw [hv] at hη
    have hw : v.1.2.2 / s = w.1.2.2 / s := by linarith only [hη]
    exact Prod.ext (Prod.ext hθ (Prod.ext hv ((div_left_inj' hs).1 hw))) hξ
  · intro y
    let v : PendulumVaryingModel := ((y.1.1,(-y.1.2.1/s,
      (A*(-y.1.2.1/s)-y.1.2.2)*s)),y.2)
    refine ⟨v,?_⟩
    rw [printedPolarHeightJacobian_eval]
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · change -s*(-y.1.2.1/s) = y.1.2.1
          calc
            -s*(-y.1.2.1/s) = (y.1.2.1/s)*s := by ring
            _ = y.1.2.1 := div_mul_cancel₀ _ (show s ≠ 0 from hs)
        · change A*(-y.1.2.1/s)-((A*(-y.1.2.1/s)-y.1.2.2)*s)/s = y.1.2.2
          rw [mul_div_cancel_right₀ _ hs]
          ring
    · rfl

theorem actualPrintedPolarPhase_mfderiv (p : PendulumPrintedPhaseCoordinates) :
    mfderiv JF IP actualPrintedPolarPhase p =
      (mfderiv JF IP (varyingMomentumAngle 1) (printedPhaseToVarying p)).comp
        (printedPolarHeightJacobian (includePrintedPhaseCoordinates p)) := by
  have hT : MDifferentiableAt JF JF printedPhaseToVarying p :=
    printedPhaseToVarying_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hV : MDifferentiableAt JF IP (varyingMomentumAngle 1) (printedPhaseToVarying p) :=
    (varyingMomentumAngle_smooth_native 1).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp p hV hT
  rw [printedPhaseToVarying_mfderiv] at h
  exact h

theorem actualPrintedPolarPhase_mfderiv_bijective (p : PendulumPrintedPhaseCoordinates) :
    Bijective (mfderiv JF IP actualPrintedPolarPhase p) := by
  rw [actualPrintedPolarPhase_mfderiv]
  exact (varyingMomentumAngle_mfderiv_bijective 1 (printedPhaseToVarying p)).comp
    (printedPolarHeightJacobian_bijective _ (pendulumInclination_sin_pos p.1.2.1).ne')

attribute [local instance] nativePrintedPolarPhaseIsManifold nativeModelPhaseIsManifold

theorem actualPrintedPolarPhase_localDiffeomorph (p : PendulumPrintedPhaseCoordinates) :
    IsLocalDiffeomorphAt JF IP ∞ actualPrintedPolarPhase p := by
  let F := actualPrintedPolarPhase
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
  have hb : Bijective L := actualPrintedPolarPhase_mfderiv_bijective p
  have hk : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hb.1
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr hb.2
  let e := ContinuousLinearEquiv.ofBijective L hk hr
  have hL : L.IsInvertible := ⟨e,ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  refine real_manifold_localDiffeomorph_from_chart F isOpen_univ
    actualPrintedPolarPhase_smooth.contMDiffOn (mem_univ p) ?_
  have hf : MDifferentiableAt JF IP F p :=
    actualPrintedPolarPhase_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h := hf.mfderiv
  have hR : range (JF : PendulumVaryingModel → PendulumVaryingModel) = univ := range_id
  rw [hR,fderivWithin_univ] at h
  change L = fderiv ℝ ((extChartAt IP (F p)) ∘ F ∘ (extChartAt JF p).symm)
    (extChartAt JF p p) at h
  rwa [← h]

#print axioms actualPrintedPolarPhase_localDiffeomorph
#print axioms printedPolarHeightFlat_hasFDerivAt
#print axioms printedPhaseToVarying_mfderiv
#print axioms printedPolarHeightJacobian_bijective
#print axioms actualPrintedPolarPhase_mfderiv_bijective
end CannasHarness.Smooth.Ch24HW18
