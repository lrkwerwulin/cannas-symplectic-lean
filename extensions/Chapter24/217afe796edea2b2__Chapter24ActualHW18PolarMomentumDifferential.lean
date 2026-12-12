import CannasHarness.Chapter24ActualHW18AmbientAxialGenerator
import CannasHarness.Chapter24ActualHW18RoundMetricSmoothEnergy
import CannasHarness.Chapter24ActualHW18OffAxisDependence

/-! The value J is zero throughout both polar cotangent fibers, but its
full derivative is nonzero at each nonzero covector there. We test a
smooth varying-base section, not the derivative restricted to a fiber. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance polarMomentumFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JA" => 𝓘(ℝ,Ambient)
local notation "JV" => 𝓘(ℝ,Model)
local notation "JD" => 𝓘(ℝ,DualModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

def ambientCovectorSphereSection (a : Ambient →L[ℝ] ℝ) (q : Sphere) : Phase :=
  Bundle.TotalSpace.mk' DualModel q (a.comp (sphereInclusionDerivative q))

theorem ambientCovectorSphereSection_smooth (a : Ambient →L[ℝ] ℝ) :
    ContMDiff IS PhaseI ∞ (ambientCovectorSphereSection a) := by
  intro q₀
  apply (contMDiffAt_hom_bundle (ambientCovectorSphereSection a)).2
  refine ⟨contMDiffAt_id,?_⟩
  let f : Sphere → DualModel := fun q => a.comp (roundTangentLocal q₀ q)
  have hf : ContMDiffAt IS JD ∞ f q₀ := contMDiffAt_const.clm_comp (roundTangentLocal_smoothAt q₀)
  refine hf.congr_of_eventuallyEq (Eventually.of_forall (fun q => ?_))
  apply ContinuousLinearMap.ext
  intro v
  change (Bundle.Trivial.trivialization Sphere ℝ).continuousLinearMapAt ℝ q
    (a (roundTangentLocal q₀ q v)) = a (roundTangentLocal q₀ q v)
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

theorem ambientCovectorSphereSection_momentum (a : Ambient →L[ℝ] ℝ) (q : Sphere) :
    nativeAngularMomentum (ambientCovectorSphereSection a q) = a (ambientAxialGenerator q.val) := by
  change a (sphereInclusionDerivative q (nativeAxialVelocity q)) = _
  rw [sphereRealOrbit_actual_ambient_generator]

theorem ambientCovectorSphereSection_recovers_original (p : Phase) :
    ambientCovectorSphereSection (innerSL ℝ (actualPendulumAmbientMetricDual p)) p.proj = p := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  apply ContinuousLinearMap.ext
  intro w
  exact (nativeRoundMetricDual_spec p w).symm

theorem actualPolarMomentumDifferential_ne_zero (p : Phase) (hp : horizontal p.proj.val = 0)
    (hα : (show DualModel from p.snd) ≠ 0) :
    actualPendulumMomentumDifferential p ≠ 0 := by
  let q := p.proj
  let w := actualPendulumAmbientMetricDual p
  let K := ambientAxialGenerator
  let a : Ambient →L[ℝ] ℝ := innerSL ℝ w
  let F := ambientCovectorSphereSection a
  have hFq : F q = p := ambientCovectorSphereSection_recovers_original p
  have hF : MDifferentiableAt IS IP F q := by
    rw [pendulumPhaseModel_withCorners]
    exact (ambientCovectorSphereSection_smooth a).contMDiffAt.mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt IP JR nativeAngularMomentum (F q) :=
    nativeAngularMomentum_contMDiff_native.contMDiffAt.mdifferentiableAt (by simp)
  let b : Ambient →L[ℝ] ℝ := a.comp K
  have he : nativeAngularMomentum ∘ F = b ∘ (Subtype.val : Sphere → Ambient) :=
    funext (ambientCovectorSphereSection_momentum a)
  have h₁ := mfderiv_comp q hJ hF
  have hb : MDifferentiableAt JA JR b q.val := b.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hS : MDifferentiableAt IS JA (Subtype.val : Sphere → Ambient) q :=
    (contMDiff_coe_sphere : ContMDiff IS JA ∞ (Subtype.val : Sphere → Ambient)).contMDiffAt.mdifferentiableAt (by simp)
  have h₂ := mfderiv_comp q hb hS
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at h₂
  have hh : (actualPendulumMomentumDifferential p).comp (mfderiv IS IP F q) =
      b.comp (sphereInclusionDerivative q) := by
    rw [he,hFq] at h₁
    exact h₁.symm.trans h₂
  have hw : w ≠ 0 := fun he => hα ((actualPendulumAmbientMetricDual_eq_zero_iff p).mp he)
  have hwz : w 2 = 0 := sphereInclusionDerivative_vertical_zero_at_poles q hp (nativeRoundMetricDual p)
  obtain ⟨v,hv⟩ := actualAxialPole_ambientHorizontal_is_tangent q hp (-K w) (by
    change -(ambientAxialGenerator w 2) = 0
    rw [ambientAxialGenerator_vertical,neg_zero])
  have hbv : K (sphereInclusionDerivative q v) = w := by
    rw [hv,map_neg,show K (K w) = -w from ambientAxialGenerator_sq_on_horizontal w hwz,neg_neg]
  have hW := congrArg (fun B : Model →L[ℝ] ℝ => B v) hh
  change actualPendulumMomentumDifferential p (mfderiv IS IP F q v) =
    ⟪w,K (sphereInclusionDerivative q v)⟫_ℝ at hW
  rw [hbv] at hW
  intro h0
  rw [h0,zero_apply] at hW
  exact hw ((inner_self_eq_zero (𝕜 := ℝ)).mp hW.symm)

def phaseAxialLocalVector (q₀ q : Sphere) : Model :=
  ((roundTangentTrivialization q₀) (nativeAxialSection q)).2

theorem phaseAxialLocalVector_smoothAt (q₀ : Sphere) :
    ContMDiffAt IS JV ∞ (phaseAxialLocalVector q₀) q₀ := by
  have h := ((contMDiffAt_totalSpace (IB := IS)).mp
    (nativeAxialSection_smooth.contMDiffAt (x := q₀))).2
  exact h

theorem actualPolarMomentumDifferential_zero_of_zero_covector (p₀ : Phase)
    (hp₀ : horizontal p₀.proj.val = 0) (hα : (show DualModel from p₀.snd) = 0) :
    actualPendulumMomentumDifferential p₀ = 0 := by
  let q₀ := p₀.proj
  let e := roundTangentTrivialization q₀
  let B : Phase → Model × DualModel := fun p =>
    (phaseAxialLocalVector q₀ p.proj,roundCovectorLocal q₀ p)
  let S := CannasHarness.Legendre.Ch20.hw15Pairing Model
  have hq₀ : q₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hB : MDifferentiableAt PhaseI 𝓘(ℝ,Model × DualModel) B p₀ := by
    rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod]
    exact (((phaseAxialLocalVector_smoothAt q₀).comp p₀ actualPhaseProjection_smooth.contMDiffAt).prodMk
      (roundCovectorLocal_smoothAt p₀)).mdifferentiableAt (by simp)
  have hB₀ : B p₀ = (0,0) := by
    apply Prod.ext
    · change (e ⟨q₀,nativeAxialVelocity q₀⟩).2 = 0
      rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq₀]
      rw [nativeAxialVelocity_eq_zero_on_axis q₀ hp₀,map_zero]
    · change (show DualModel from p₀.snd).comp (e.symmL ℝ q₀) = 0
      rw [hα,zero_comp]
  have hSC : ContDiff ℝ ∞ S := contDiff_snd.clm_apply contDiff_fst
  have hDeriv := (hSC.contDiffAt (x := B p₀)).differentiableAt (by simp)
  have hd := hDeriv.hasFDerivAt
  have hD : fderiv ℝ S (B p₀) = 0 := by
    rw [hB₀,CannasHarness.Legendre.Ch20.hw15Pairing_fderiv]
    apply ContinuousLinearMap.ext
    intro w
    change (0 : DualModel) w.1 + w.2 0 = (0 : ℝ)
    rw [zero_apply,map_zero,zero_add]
  rw [hD] at hd
  have H := hd.hasMFDerivAt.comp p₀ hB.hasMFDerivAt
  rw [zero_comp] at H
  have he : nativeAngularMomentum =ᶠ[𝓝 p₀] S ∘ B := by
    have hN := actualPhaseProjection_smooth.continuous.continuousAt (x := p₀)
      (e.open_baseSet.mem_nhds hq₀)
    filter_upwards [hN] with p hp
    let L := e.continuousLinearEquivAt ℝ p.proj hp
    change p.snd (nativeAxialVelocity p.proj) =
      p.snd (e.symmL ℝ p.proj ((e (nativeAxialSection p.proj)).2))
    have hL : L (nativeAxialVelocity p.proj) = (e (nativeAxialSection p.proj)).2 := by
      calc
        _ = e.continuousLinearMapAt ℝ p.proj (nativeAxialVelocity p.proj) :=
          congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hp) _
        _ = _ := e.continuousLinearMapAt_apply_of_mem ℝ hp _
    have hInv := congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) hp)
      (L (nativeAxialVelocity p.proj))
    rw [← hL,← hInv]
    exact congrArg p.snd (L.symm_apply_apply (nativeAxialVelocity p.proj)).symm
  have hdJ := (H.congr_of_eventuallyEq he).mfderiv
  rw [actualPendulumMomentumDifferential,pendulumPhaseModel_withCorners]
  exact hdJ

#print axioms ambientCovectorSphereSection_smooth
#print axioms actualPolarMomentumDifferential_ne_zero
#print axioms actualPolarMomentumDifferential_zero_of_zero_covector
end CannasHarness.Smooth.Ch24HW18
