import CannasHarness.Chapter24ActualHW18RoundMetricSmoothEnergy
import CannasHarness.Chapter24ActualHW18OffAxisDependence

/-! True vertical derivative of the round energy and its full
differential at a zero polar covector. North and south are handled by
orthogonality of the real sphere tangent plane, not an angular chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance polarEnergyFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JA" => 𝓘(ℝ,Ambient)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem actualNativeRoundMetricDual_smul (p : Phase) (a : ℝ) :
    nativeRoundMetricDual (Bundle.TotalSpace.mk' DualModel p.proj (a • p.snd)) =
      a • nativeRoundMetricDual p := by
  let q : Phase := Bundle.TotalSpace.mk' DualModel p.proj (a • p.snd)
  apply nativeRoundCovectorDual_unique q _ _ (nativeRoundMetricDual_spec q)
  intro v
  change a * p.snd v =
    ⟪sphereInclusionDerivative p.proj (a • nativeRoundMetricDual p),sphereInclusionDerivative p.proj v⟫_ℝ
  rw [map_smul,real_inner_smul_left,← nativeRoundMetricDual_spec p v]

theorem actualPendulumAmbientMetricDual_scaleCurve (p : Phase) (t : ℝ) :
    actualPendulumAmbientMetricDual (phaseScaleCurve p t) = (1+t) • actualPendulumAmbientMetricDual p := by
  change sphereInclusionDerivative p.proj
    (nativeRoundMetricDual (Bundle.TotalSpace.mk' DualModel p.proj ((1+t) • p.snd))) = _
  rw [actualNativeRoundMetricDual_smul,map_smul]
  rfl

theorem actualSphericalPendulumEnergy_vertical_derivative (p : Phase) :
    HasDerivAt (actualSphericalPendulumEnergy ∘ phaseScaleCurve p)
      (‖actualPendulumAmbientMetricDual p‖^2) 0 := by
  let w := actualPendulumAmbientMetricDual p
  have he : actualSphericalPendulumEnergy ∘ phaseScaleCurve p =
      fun t : ℝ => (1+t)^2*‖w‖^2/2 + axialHeight p.proj := by
    funext t
    change ‖actualPendulumAmbientMetricDual (phaseScaleCurve p t)‖^2/2 + axialHeight p.proj =
      (1+t)^2*‖w‖^2/2+axialHeight p.proj
    rw [actualPendulumAmbientMetricDual_scaleCurve,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hh := ((((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow 2).mul_const
    (‖w‖^2)).div_const (2 : ℝ)
  rw [he]
  have h := hh.add_const (axialHeight p.proj)
  change HasDerivAt (fun t : ℝ => (1+t)^2*‖w‖^2/2+axialHeight p.proj)
    ((2 : ℝ)*(1+0)^(2-1 : ℕ)*1*‖w‖^2/2) 0 at h
  have h0 : (2 : ℝ)*(1+0)^(2-1 : ℕ)*1*‖w‖^2/2 = ‖w‖^2 := by ring
  rwa [h0] at h

theorem actualPolarHeightDerivative_zero (q : Sphere) (hq : horizontal q.val = 0) :
    mfderiv IS JR axialHeight q = 0 := by
  let A := ambientCoord 2
  have ha : MDifferentiableAt JA JR A q.val := A.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hS : MDifferentiableAt IS JA (Subtype.val : Sphere → Ambient) q :=
    (contMDiff_coe_sphere : ContMDiff IS JA ∞ (Subtype.val : Sphere → Ambient)).contMDiffAt.mdifferentiableAt (by simp)
  have hh := mfderiv_comp q ha hS
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at hh
  change mfderiv IS JR axialHeight q = A.comp (sphereInclusionDerivative q) at hh
  rw [hh]
  exact ContinuousLinearMap.ext (sphereInclusionDerivative_vertical_zero_at_poles q hq)

theorem actualPolarEnergyDifferential_zero_of_zero_covector (p : Phase)
    (hp : horizontal p.proj.val = 0) (hα : (show DualModel from p.snd) = 0) :
    actualPendulumEnergyDifferential p = 0 := by
  let W := actualPendulumAmbientMetricDual
  let H₁ : Ambient → ℝ := fun w => ‖w‖^2/2
  have hW : W p = 0 := (actualPendulumAmbientMetricDual_eq_zero_iff p).mpr hα
  have hd : HasFDerivAt H₁ (0 : Ambient →L[ℝ] ℝ) (W p) := by
    rw [hW]
    have h := (hasStrictFDerivAt_norm_sq (0 : Ambient)).hasFDerivAt
    have hZ : HasFDerivAt (fun x : Ambient => ‖x‖^2) (0 : Ambient →L[ℝ] ℝ) (0 : Ambient) := by
      simpa only [map_zero,smul_zero] using h
    have hc : HasFDerivAt (fun x : Ambient => (1/2 : ℝ)*‖x‖^2)
        (0 : Ambient →L[ℝ] ℝ) (0 : Ambient) := by
      simpa only [smul_zero] using hZ.const_mul (1/2 : ℝ)
    have he : H₁ = (fun x : Ambient => (1/2 : ℝ)*‖x‖^2) := by
      funext x
      unfold H₁
      ring
    rwa [he]
  have hdW : MDifferentiableAt PhaseI JA W p :=
    actualPendulumAmbientMetricDual_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h1 := hd.hasMFDerivAt.comp p hdW.hasMFDerivAt
  rw [zero_comp] at h1
  have hP : MDifferentiableAt PhaseI IS (fun q : Phase => q.proj) p :=
    actualPhaseProjection_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have ht : MDifferentiableAt IS JR axialHeight p.proj :=
    axialHeight_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h2 := ht.hasMFDerivAt.comp p hP.hasMFDerivAt
  rw [actualPolarHeightDerivative_zero p.proj hp,zero_comp] at h2
  have he := h1.add h2
  rw [zero_add] at he
  rw [actualPendulumEnergyDifferential,pendulumPhaseModel_withCorners]
  exact he.mfderiv

#print axioms actualNativeRoundMetricDual_smul
#print axioms actualSphericalPendulumEnergy_vertical_derivative
#print axioms actualPolarHeightDerivative_zero
#print axioms actualPolarEnergyDifferential_zero_of_zero_covector
end CannasHarness.Smooth.Ch24HW18
