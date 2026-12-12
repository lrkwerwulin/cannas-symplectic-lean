import CannasHarness.Chapter24ActualHW18VaryingMomentumCanonical
import CannasHarness.Chapter24ActualHW18ReducedHamiltonEquations

/-! Original round energy in the genuine four coordinates, and its full
differential. Only the new j derivative is calculated; the exact
fixed-j height-momentum derivative is inherited from Homework 18 (6). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance varyingEnergyFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "JR" => 𝓘(ℝ,ℝ)

def sphericalAngularSpeed (j z : ℝ) : ℝ := j/(1-z^2)

def sphericalVaryingEnergy (x : PendulumVaryingModel) : ℝ :=
  sphericalReducedHeightEnergy x.2 x.1.2.1 x.1.2.2

theorem varyingMomentumAngle_energy (g : Circle) (p : PendulumVaryingCoordinates) :
    actualSphericalPendulumEnergy (varyingMomentumAngle g p) =
      sphericalVaryingEnergy (includeVaryingCoordinates p) :=
  (actualSphericalPendulumEnergy_turn _ _).trans (actualSphericalPendulumEnergy_meridian _ _ _)

private def varyingEnergyReduction : PendulumVaryingModel →L[ℝ] PendulumReducedModel :=
  (ContinuousLinearMap.snd ℝ ℝ PendulumReducedModel).comp
    (ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ)

private def varyingEnergyMomentum : PendulumVaryingModel →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ PendulumAngularModel ℝ

private def varyingEnergyHeight : PendulumVaryingModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp varyingEnergyReduction

def sphericalVaryingDifferential (x : PendulumVaryingModel) :
    PendulumVaryingModel →L[ℝ] ℝ :=
  (pendulumReducedDifferential x.2 x.1.2).comp varyingEnergyReduction +
    sphericalAngularSpeed x.2 x.1.2.1 • varyingEnergyMomentum

def sphericalVaryingHamiltonianVector (x : PendulumVaryingModel) : PendulumVaryingModel :=
  ((sphericalAngularSpeed x.2 x.1.2.1,
     (pendulumReducedHorizontal x.1.2,pendulumReducedVertical x.2 x.1.2)),0)

theorem sphericalVaryingDifferential_eval (x v : PendulumVaryingModel) :
    sphericalVaryingDifferential x v =
      sphericalAngularSpeed x.2 x.1.2.1 * v.2 +
        (pendulumReducedHorizontal x.1.2 * v.1.2.2 -
          pendulumReducedVertical x.2 x.1.2 * v.1.2.1) := by
  change (-pendulumReducedVertical x.2 x.1.2) * v.1.2.1 +
    pendulumReducedHorizontal x.1.2 * v.1.2.2 +
    sphericalAngularSpeed x.2 x.1.2.1 * v.2 = _
  ring

theorem sphericalVaryingEnergy_hasFDerivAt (p : PendulumVaryingCoordinates) :
    HasFDerivAt sphericalVaryingEnergy (sphericalVaryingDifferential (includeVaryingCoordinates p))
      (includeVaryingCoordinates p) := by
  let x := includeVaryingCoordinates p
  let R := varyingEnergyReduction
  let J := varyingEnergyMomentum
  let Z := varyingEnergyHeight
  let z : pendulumReducedOpen := ⟨x.1.2,p.1.2.1.property⟩
  have hx : 1-(Z x)^2 ≠ 0 := (axialRadicand_positive p.1.2.1).ne'
  have hb : HasFDerivAt (fun y : PendulumReducedModel => sphericalReducedHeightEnergy x.2 y.1 y.2)
      (pendulumReducedDifferential x.2 x.1.2) (R x) :=
    reducedHamiltonianAmbient_hasFDerivAt x.2 z
  have hBase : HasFDerivAt (fun y => sphericalReducedHeightEnergy x.2 (R y).1 (R y).2)
      ((pendulumReducedDifferential x.2 x.1.2).comp R) x := hb.comp x R.hasFDerivAt
  let Δ : PendulumVaryingModel → ℝ := fun y => J y - J x
  let Den : PendulumVaryingModel → ℝ := fun y => 1-(Z y)^2
  let Num : PendulumVaryingModel → ℝ := fun y => J y+J x
  let W : PendulumVaryingModel → ℝ := fun y => (Num y/Den y)/2
  have hΔ : HasFDerivAt Δ J x := J.hasFDerivAt.sub_const (J x)
  have hRad : DifferentiableAt ℝ Den x :=
    (differentiableAt_const (c := (1 : ℝ))).sub (Z.differentiableAt.pow 2)
  have hnum : DifferentiableAt ℝ Num x := J.differentiableAt.add_const (J x)
  have hW : DifferentiableAt ℝ W x := by
    unfold W
    simp_rw [div_eq_mul_inv]
    exact (hnum.mul (hRad.inv (show Den x ≠ 0 from hx))).mul (differentiableAt_const (c := ((2 : ℝ)⁻¹)))
  have hWx : W x = sphericalAngularSpeed x.2 x.1.2.1 := by
    change ((x.2+x.2)/(1-x.1.2.1^2))/2 = x.2/(1-x.1.2.1^2)
    rw [add_div]
    ring
  have hΔx : Δ x = 0 := sub_self _
  have hCorr : HasFDerivAt (fun y => Δ y*W y)
      (sphericalAngularSpeed x.2 x.1.2.1 • J) x := by
    have h := hΔ.mul hW.hasFDerivAt
    exact h.congr_fderiv (by simp only [hΔx,hWx,zero_smul,zero_add])
  have h := hBase.add hCorr
  have hEq : (fun y => sphericalReducedHeightEnergy x.2 (R y).1 (R y).2 + Δ y*W y) =
      sphericalVaryingEnergy := by
    funext y
    change sphericalReducedHeightEnergy x.2 y.1.2.1 y.1.2.2 +
      (y.2-x.2)*(((y.2+x.2)/(1-y.1.2.1^2))/2) =
      sphericalReducedHeightEnergy y.2 y.1.2.1 y.1.2.2
    unfold sphericalReducedHeightEnergy
    simp only [div_eq_mul_inv]
    ring
  change HasFDerivAt (fun y => sphericalReducedHeightEnergy x.2 (R y).1 (R y).2 + Δ y*W y) _ x at h
  rw [hEq] at h
  exact h

theorem varyingMomentumAngle_energy_mfderiv (g : Circle) (p : PendulumVaryingCoordinates) :
    HasMFDerivAt JF JR (actualSphericalPendulumEnergy ∘ varyingMomentumAngle g) p
      (sphericalVaryingDifferential (includeVaryingCoordinates p)) := by
  have hI : MDifferentiableAt JF JF includeVaryingCoordinates p :=
    includeVaryingCoordinates_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hI' : HasMFDerivAt JF JF includeVaryingCoordinates p
      (ContinuousLinearMap.id ℝ PendulumVaryingModel) := by
    rw [← includeVaryingCoordinates_mfderiv p]
    exact hI.hasMFDerivAt
  have hs := (sphericalVaryingEnergy_hasFDerivAt p).hasMFDerivAt.comp p hI'
  have he : actualSphericalPendulumEnergy ∘ varyingMomentumAngle g =
      sphericalVaryingEnergy ∘ includeVaryingCoordinates := funext (varyingMomentumAngle_energy g)
  rw [he]
  exact hs

#print axioms varyingMomentumAngle_energy
#print axioms sphericalVaryingEnergy_hasFDerivAt
#print axioms varyingMomentumAngle_energy_mfderiv
end CannasHarness.Smooth.Ch24HW18
