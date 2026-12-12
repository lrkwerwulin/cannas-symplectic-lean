import CannasHarness.Chapter24ActualHW18RoundMetricTrivialization
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smoothness of the actual round covector-to-vector dual and kinetic
energy in all native cotangent fibers. The smooth inverse is local to
the genuine positive definite round Gram operator in each bundle chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance roundMetricEnergyFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JV" => 𝓘(ℝ,Model)
local notation "JA" => 𝓘(ℝ,Ambient)
local notation "JB" => 𝓘(ℝ,Model →L[ℝ] Ambient)
local notation "JD" => 𝓘(ℝ,DualModel)
local notation "JG" => 𝓘(ℝ,Model →L[ℝ] DualModel)
local notation "JI" => 𝓘(ℝ,DualModel →L[ℝ] Model)

abbrev roundTangentLocalEquiv (q₀ q : Sphere) (hq : q ∈ (roundTangentTrivialization q₀).baseSet) :=
  (roundTangentTrivialization q₀).continuousLinearEquivAt ℝ q hq

theorem roundTangentLocal_eq (q₀ q : Sphere) (hq : q ∈ (roundTangentTrivialization q₀).baseSet)
    (v : Model) :
    roundTangentLocal q₀ q v = sphereInclusionDerivative q ((roundTangentLocalEquiv q₀ q hq).symm v) := by
  have h := congrFun ((roundTangentTrivialization q₀).symm_continuousLinearEquivAt_eq (R := ℝ) hq) v
  exact congrArg (sphereInclusionDerivative q) h.symm

theorem roundGramLocal_eval (q₀ q : Sphere) (hq : q ∈ (roundTangentTrivialization q₀).baseSet)
    (v w : Model) :
    roundGramLocal q₀ q v w =
      nativeRoundPairing q ((roundTangentLocalEquiv q₀ q hq).symm v)
        ((roundTangentLocalEquiv q₀ q hq).symm w) := by
  rw [roundGramLocal,roundGramOfLinear_apply,roundTangentLocal_eq q₀ q hq,roundTangentLocal_eq q₀ q hq]
  rfl

theorem roundGramLocal_bijective (q₀ q : Sphere) (hq : q ∈ (roundTangentTrivialization q₀).baseSet) :
    Bijective (roundGramLocal q₀ q) := by
  let E := roundTangentLocalEquiv q₀ q hq
  constructor
  · intro v w h
    apply E.symm.injective
    apply nativeRoundPairing_inj
    apply ContinuousLinearMap.ext
    intro u
    have he := congrArg (fun L : DualModel => L (E u)) h
    rw [roundGramLocal_eval q₀ q hq,roundGramLocal_eval q₀ q hq] at he
    change nativeRoundPairing q (E.symm v) (E.symm (E u)) =
      nativeRoundPairing q (E.symm w) (E.symm (E u)) at he
    rwa [E.symm_apply_apply] at he
  · intro α
    obtain ⟨u,hu⟩ := nativeRoundPairing_surj q (α.comp E.toContinuousLinearMap)
    refine ⟨E u,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    rw [roundGramLocal_eval q₀ q hq]
    change nativeRoundPairing q (E.symm (E u)) (E.symm v) = α v
    rw [E.symm_apply_apply,hu]
    change α (E (E.symm v)) = α v
    rw [E.apply_symm_apply]

def roundGramLocalEquiv (q₀ q : Sphere) (hq : q ∈ (roundTangentTrivialization q₀).baseSet) :
    Model ≃L[ℝ] DualModel :=
  ContinuousLinearEquiv.ofBijective (roundGramLocal q₀ q)
    (LinearMap.ker_eq_bot.mpr (roundGramLocal_bijective q₀ q hq).1)
    (LinearMap.range_eq_top.mpr (roundGramLocal_bijective q₀ q hq).2)

theorem roundGramLocalEquiv_coe (q₀ q : Sphere) (hq : q ∈ (roundTangentTrivialization q₀).baseSet) :
    (roundGramLocalEquiv q₀ q hq : Model →L[ℝ] DualModel) = roundGramLocal q₀ q :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

theorem roundGramLocal_metricDual (q₀ : Sphere) (p : Phase)
    (hp : p.proj ∈ (roundTangentTrivialization q₀).baseSet) :
    roundGramLocal q₀ p.proj ((roundTangentLocalEquiv q₀ p.proj hp) (nativeRoundMetricDual p)) =
      roundCovectorLocal q₀ p := by
  apply ContinuousLinearMap.ext
  intro w
  rw [roundGramLocal_eval q₀ p.proj hp,ContinuousLinearEquiv.symm_apply_apply]
  have hh := nativeRoundMetricDual_spec p ((roundTangentLocalEquiv q₀ p.proj hp).symm w)
  change p.snd ((roundTangentLocalEquiv q₀ p.proj hp).symm w) =
    nativeRoundPairing p.proj (nativeRoundMetricDual p)
      ((roundTangentLocalEquiv q₀ p.proj hp).symm w) at hh
  rw [← hh]
  have h := congrFun ((roundTangentTrivialization q₀).symm_continuousLinearEquivAt_eq (R := ℝ) hp) w
  exact congrArg p.snd h

def actualPendulumAmbientMetricDual (p : Phase) : Ambient :=
  sphereInclusionDerivative p.proj (nativeRoundMetricDual p)

theorem actualPendulumAmbientMetricDual_local (q₀ : Sphere) (p : Phase)
    (hp : p.proj ∈ (roundTangentTrivialization q₀).baseSet) :
    actualPendulumAmbientMetricDual p =
      roundTangentLocal q₀ p.proj
        ((roundGramLocal q₀ p.proj).inverse (roundCovectorLocal q₀ p)) := by
  rw [← roundGramLocalEquiv_coe q₀ p.proj hp,ContinuousLinearMap.inverse_equiv,
    ← roundGramLocal_metricDual q₀ p hp,← roundGramLocalEquiv_coe q₀ p.proj hp]
  change actualPendulumAmbientMetricDual p = roundTangentLocal q₀ p.proj
    ((roundGramLocalEquiv q₀ p.proj hp).symm
      ((roundGramLocalEquiv q₀ p.proj hp) ((roundTangentLocalEquiv q₀ p.proj hp) (nativeRoundMetricDual p))))
  rw [ContinuousLinearEquiv.symm_apply_apply,roundTangentLocal_eq q₀ p.proj hp,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 550000 in
theorem actualPendulumAmbientMetricDual_smooth :
    ContMDiff PhaseI JA ∞ actualPendulumAmbientMetricDual := by
  intro p₀
  let q₀ := p₀.proj
  let e := roundTangentTrivialization q₀
  have hq₀ : q₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let A := roundGramLocalEquiv q₀ q₀ hq₀
  let K : (Model →L[ℝ] DualModel) → DualModel →L[ℝ] Model := ContinuousLinearMap.inverse
  have hK : ContMDiffAt JG JI ∞ K (roundGramLocal q₀ q₀) := by
    rw [← roundGramLocalEquiv_coe q₀ q₀ hq₀]
    exact (contDiffAt_map_inverse A).contMDiffAt
  have hπ : ContMDiffAt PhaseI IS ∞ (fun p : Phase => p.proj) p₀ :=
    actualPhaseProjection_smooth.contMDiffAt
  have hG : ContMDiffAt PhaseI JG ∞ (roundGramLocal q₀ ∘ (fun p : Phase => p.proj)) p₀ :=
    (roundGramLocal_smoothAt q₀).comp p₀ hπ
  have hIK : ContMDiffAt PhaseI JI ∞ (fun p : Phase => K (roundGramLocal q₀ p.proj)) p₀ :=
    hK.comp p₀ hG
  have hU : ContMDiffAt PhaseI JV ∞
      (fun p : Phase => (K (roundGramLocal q₀ p.proj)) (roundCovectorLocal q₀ p)) p₀ :=
    hIK.clm_apply (roundCovectorLocal_smoothAt p₀)
  have hA : ContMDiffAt PhaseI JB ∞ (roundTangentLocal q₀ ∘ (fun p : Phase => p.proj)) p₀ :=
    (roundTangentLocal_smoothAt q₀).comp p₀ hπ
  refine (hA.clm_apply hU).congr_of_eventuallyEq ?_
  have hN := actualPhaseProjection_smooth.continuous.continuousAt (x := p₀)
    (e.open_baseSet.mem_nhds hq₀)
  filter_upwards [hN] with p hp
  exact actualPendulumAmbientMetricDual_local q₀ p hp

theorem actualSphericalPendulumEnergy_smooth_all : ContMDiff PhaseI JR ∞ actualSphericalPendulumEnergy := by
  let F : Ambient → ℝ := fun x => ‖x‖^2 / 2
  have hF : ContMDiff JA JR ∞ F :=
    ((contDiff_norm_sq ℝ : ContDiff ℝ ∞ (fun x : Ambient => ‖x‖^2)).div_const (2 : ℝ)).contMDiff
  exact (hF.comp actualPendulumAmbientMetricDual_smooth).add
    (axialHeight_smooth.comp actualPhaseProjection_smooth)

theorem actualPendulumAmbientMetricDual_eq_zero_iff (p : Phase) :
    actualPendulumAmbientMetricDual p = 0 ↔ (show DualModel from p.snd) = 0 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    have he := nativeRoundMetricDual_spec p w
    change p.snd w = ⟪actualPendulumAmbientMetricDual p,sphereInclusionDerivative p.proj w⟫_ℝ at he
    rw [h,inner_zero_left] at he
    exact he
  · intro hp
    let α : DualModel := p.snd
    have hα : α=0 := hp
    have hz : IsNativeRoundCovectorDual p 0 := by
      intro w
      change α w = ⟪sphereInclusionDerivative p.proj 0,sphereInclusionDerivative p.proj w⟫_ℝ
      rw [hα,zero_apply,map_zero,inner_zero_left]
    have he := nativeRoundCovectorDual_unique p (nativeRoundMetricDual p) 0 (nativeRoundMetricDual_spec p) hz
    change sphereInclusionDerivative p.proj (nativeRoundMetricDual p) = 0
    rw [he,map_zero]

#print axioms roundGramLocal_bijective
#print axioms roundGramLocal_metricDual
#print axioms actualPendulumAmbientMetricDual_smooth
#print axioms actualSphericalPendulumEnergy_smooth_all
#print axioms actualPendulumAmbientMetricDual_eq_zero_iff
end CannasHarness.Smooth.Ch24HW18
