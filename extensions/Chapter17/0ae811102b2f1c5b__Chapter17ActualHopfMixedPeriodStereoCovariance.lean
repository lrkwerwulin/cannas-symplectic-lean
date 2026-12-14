import CannasHarness.Chapter17ActualHopfSignedMixedPeriod
import CannasHarness.Chapter11ActualS3TrueInversionJet
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Actual stereographic change on the real Hopf clock sheets. The
clock is fixed, the spatial jet is the verified inversion jet, and the
genuine signed mesh period transforms as a covector. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 85000

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology BigOperators

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3PrimitiveCoordinates
open Smooth.Ch11ActualRadialMesh
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

def hopfClockStereoSwitch (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (p : HopfClockPlane) : HopfClockPlane :=
  (p.1,actualStereoSwitch s hs ht p.2)

def hopfClockStereoBlockJet (x : X3) : HopfClockPlane →L[ℝ] HopfClockPlane :=
  (ContinuousLinearMap.fst ℝ ℝ X3).prod
    ((actualInversionJet x).comp (ContinuousLinearMap.snd ℝ ℝ X3))

theorem hopfClockStereoBlockJet_apply (x : X3) (a : ℝ) (v : X3) :
    hopfClockStereoBlockJet x (a,v) = (a,actualInversionJet x v) := rfl

theorem hopfClockStereoBlockJet_clock (x : X3) :
    hopfClockStereoBlockJet x (1,0) = (1,0) := by
  rw [hopfClockStereoBlockJet_apply,map_zero]

theorem hopfClockStereoSwitch_hasFDerivAt (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    {p : HopfClockPlane} (hp : p.2 ≠ 0) :
    HasFDerivAt (hopfClockStereoSwitch s hs ht) (hopfClockStereoBlockJet p.2) p := by
  have h₁ : HasFDerivAt (Prod.fst : HopfClockPlane → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ X3) p := hasFDerivAt_fst
  have h₂ : HasFDerivAt (Prod.snd : HopfClockPlane → X3)
      (ContinuousLinearMap.snd ℝ ℝ X3) p := hasFDerivAt_snd
  have h₃ : HasFDerivAt (fun q : HopfClockPlane => actualStereoSwitch s hs ht q.2)
      ((actualInversionJet p.2).comp (ContinuousLinearMap.snd ℝ ℝ X3)) p :=
    (actual_stereo_switch_true_fderiv s hs ht hp).comp p h₂
  exact h₁.prodMk h₃

theorem hopfClockSheet_stereoSwitch (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    {p : HopfClockPlane} (hp : p.2 ≠ 0) :
    hopfClockSheet (-s) ht (hopfClockStereoSwitch s hs ht p) = hopfClockSheet s hs p := by
  have hy : actualStereoFrom s hs p.2 ∈ (actualStereo (-s) ht).source :=
    (actual_stereo_from_eq_opposite_pole_iff s hs ht p.2).not.mpr hp
  refine Prod.ext rfl ?_
  exact (actualStereo (-s) ht).left_inv hy

theorem hopfClockSheet_mfderiv_stereoSwitch (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    {p : HopfClockPlane} (hp : p.2 ≠ 0) :
    (mfderiv I₀ Iₚ (hopfClockSheet s hs) p : HopfClockPlane →L[ℝ] HopfClockPlane) =
      (show HopfClockPlane →L[ℝ] HopfClockPlane from
        mfderiv I₀ Iₚ (hopfClockSheet (-s) ht) (hopfClockStereoSwitch s hs ht p)).comp
          (hopfClockStereoBlockJet p.2) := by
  let T := hopfClockStereoSwitch s hs ht
  let A := hopfClockSheet s hs
  let B := hopfClockSheet (-s) ht
  have hO : IsOpen ((Prod.snd : HopfClockPlane → X3) ⁻¹' ({0}ᶜ : Set X3)) :=
    isOpen_compl_singleton.preimage continuous_snd
  have hE : B ∘ T =ᶠ[𝓝 p] A := by
    filter_upwards [hO.mem_nhds (show p ∈
      ((Prod.snd : HopfClockPlane → X3) ⁻¹' ({0}ᶜ : Set X3)) from hp)] with q hq
    exact hopfClockSheet_stereoSwitch s hs ht hq
  have hT := hopfClockStereoSwitch_hasFDerivAt s hs ht hp
  have hTd : MDifferentiableAt I₀ I₀ T p := hT.differentiableAt.mdifferentiableAt
  have hB : MDifferentiableAt I₀ Iₚ B (T p) :=
    (hopfClockSheet_contMDiff (-s) ht).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p hB hTd
  have hjet : mfderiv I₀ I₀ T p = hopfClockStereoBlockJet p.2 := by
    rw [mfderiv_eq_fderiv]
    exact hT.fderiv
  rw [hE.mfderiv_eq (I:=I₀) (I':=Iₚ),hjet] at hcomp
  exact hcomp

theorem hopfClockPullback_stereo_covariance (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1) {p : HopfClockPlane} (hp : p.2 ≠ 0) :
    hopfClockPullback Ω s hs p =
      (hopfClockPullback Ω (-s) ht (hopfClockStereoSwitch s hs ht p)).bilinearComp
        (hopfClockStereoBlockJet p.2) (hopfClockStereoBlockJet p.2) := by
  let T := hopfClockStereoSwitch s hs ht
  let A : HopfRealProduct → HopfClockBilinear := fun q => Ω q
  let N : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ (hopfClockSheet s hs) p
  let S : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ (hopfClockSheet (-s) ht) (T p)
  let J := hopfClockStereoBlockJet p.2
  have hA : A (hopfClockSheet s hs p) = A (hopfClockSheet (-s) ht (T p)) :=
    congrArg A (hopfClockSheet_stereoSwitch s hs ht hp).symm
  have hD : N = S.comp J := hopfClockSheet_mfderiv_stereoSwitch s hs ht hp
  calc
    hopfClockPullback Ω s hs p =
        (A (hopfClockSheet (-s) ht (T p))).bilinearComp (S.comp J) (S.comp J) :=
      congrArg₂ (fun (G : HopfClockBilinear) (L : HopfClockPlane →L[ℝ] HopfClockPlane) =>
        G.bilinearComp L L) hA hD
    _ = _ := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      rfl

theorem hopfClockMixedTensor_stereo_covariance (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1) {x : X3} (hx : x ≠ 0) (t : ℝ) :
    hopfClockMixedTensor (hopfClockPullback Ω s hs) (x,t) =
      (hopfClockMixedTensor (hopfClockPullback Ω (-s) ht) (actualStereoSwitch s hs ht x,t)).comp
        (actualInversionJet x) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [ContinuousLinearMap.comp_apply,hopfClockMixedTensor_apply,hopfClockMixedTensor_apply,
    hopfClockPullback_stereo_covariance Ω s hs ht (p:=(t,x)) hx,
    ContinuousLinearMap.bilinearComp_apply]
  change hopfClockPullback Ω (-s) ht (t,actualStereoSwitch s hs ht x)
      (hopfClockStereoBlockJet x (1,0)) (hopfClockStereoBlockJet x (0,u)) =
    hopfClockPullback Ω (-s) ht (t,actualStereoSwitch s hs ht x) (1,0) (0,actualInversionJet x u)
  simp only [hopfClockStereoBlockJet_apply,map_zero]

/-- The mixed clock period on one true stereo chart is the pullback
of the other by the actual spatial derivative, not a scalar invariant. -/
theorem hopfActualMixedPeriod_stereo_covariance_jet (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht))
    {x : X3} (hx : x ≠ 0) :
    hopfMixedPeriod (hopfClockPullback Ω s hs) x =
      (hopfMixedPeriod (hopfClockPullback Ω (-s) ht) (actualStereoSwitch s hs ht x)).comp
        (actualInversionJet x) := by
  let F := hopfClockMixedTensor (hopfClockPullback Ω s hs)
  let G := hopfClockMixedTensor (hopfClockPullback Ω (-s) ht)
  let y := actualStereoSwitch s hs ht x
  let L : HopfSpatialCovector →L[ℝ] HopfSpatialCovector :=
    (ContinuousLinearMap.compL ℝ X3 X3 ℝ).flip (actualInversionJet x)
  have h1 := (actual_joint_mesh_limit_uniform_on_compact
    (isCompact_singleton : IsCompact ({x} : Set X3))
    (hopfClockMixedTensor_contDiff hN).continuous.continuousOn).tendsto_at (mem_singleton x)
  have h2 := (actual_joint_mesh_limit_uniform_on_compact
    (isCompact_singleton : IsCompact ({y} : Set X3))
    (hopfClockMixedTensor_contDiff hS).continuous.continuousOn).tendsto_at (mem_singleton y)
  have h2' : Tendsto (fun n : ℕ => L (meshAverage (fun t => G (y,t)) (n+1)))
      atTop (𝓝 (L (jointMeshLimit G y))) := L.continuous.continuousAt.tendsto.comp h2
  have hEq : (fun n : ℕ => L (meshAverage (fun t => G (y,t)) (n+1))) =
      (fun n : ℕ => meshAverage (fun t => F (x,t)) (n+1)) := by
    funext n
    calc
      L (meshAverage (fun t => G (y,t)) (n+1)) =
          meshAverage (fun t => L (G (y,t))) (n+1) := by simp [meshAverage]
      _ = _ := by
        apply congrArg (fun f : ℝ → HopfSpatialCovector => meshAverage f (n+1))
        funext t
        exact (hopfClockMixedTensor_stereo_covariance Ω s hs ht hx t).symm
  rw [hEq] at h2'
  exact tendsto_nhds_unique h1 h2'

theorem hopfActualMixedPeriod_stereo_covariance (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht))
    {x : X3} (hx : x ≠ 0) :
    hopfMixedPeriod (hopfClockPullback Ω s hs) x =
      (hopfMixedPeriod (hopfClockPullback Ω (-s) ht) (actualStereoSwitch s hs ht x)).comp
        (fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) x) := by
  rw [(actual_stereo_switch_true_fderiv s hs ht hx).fderiv]
  exact hopfActualMixedPeriod_stereo_covariance_jet Ω s hs ht hN hS hx

#print axioms hopfClockStereoBlockJet_apply
#print axioms hopfClockStereoBlockJet_clock
#print axioms hopfClockStereoSwitch_hasFDerivAt
#print axioms hopfClockSheet_stereoSwitch
#print axioms hopfClockSheet_mfderiv_stereoSwitch
#print axioms hopfClockPullback_stereo_covariance
#print axioms hopfClockMixedTensor_stereo_covariance
#print axioms hopfActualMixedPeriod_stereo_covariance_jet
#print axioms hopfActualMixedPeriod_stereo_covariance
end CannasHarness.Ch17ActualHopf

