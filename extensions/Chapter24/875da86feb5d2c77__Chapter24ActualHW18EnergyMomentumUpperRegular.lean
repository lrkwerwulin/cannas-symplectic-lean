import CannasHarness.Chapter24ActualHW18EnergyMomentumTopology
import CannasHarness.Chapter24ActualHW18RelativeEquilibriumDifferentials

/-! The original ambient energy-momentum map is submersive on the upper
fiber, including both turning circles. The failure of rank on the
bottom is not imposed as a property of its chosen parametrization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Function Set Bundle
namespace CannasHarness.Smooth.Ch24HW18

local instance upperRegularFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)

private theorem independent_real_pair_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L M : E →L[ℝ] ℝ)
    (v : E) (hv : M v = 1) (hind : ∀ a : ℝ, L ≠ a • M) :
    Surjective (L.prod M) := by
  have hk : ∃ w : E, M w=0 ∧ L w≠0 := by
    by_contra! hx
    apply hind (L v)
    apply ContinuousLinearMap.ext
    intro z
    have hz : M (z-M z • v) = 0 := by
      rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
    have hL := hx (z-M z • v) hz
    rw [map_sub,map_smul,smul_eq_mul] at hL
    change L z = L v * M z
    exact (sub_eq_zero.mp hL).trans (mul_comm _ _)
  obtain ⟨w,hw,hL⟩ := hk
  intro r
  let t := (r.1-r.2*L v)/L w
  refine ⟨r.2 • v+t • w,Prod.ext ?_ ?_⟩
  · change L (r.2 • v+t • w) = r.1
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hL]
    ring
  · change M (r.2 • v+t • w) = r.2
    rw [map_add,map_smul,map_smul,hv,hw,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,add_zero]

theorem actualEnergyMomentumUpper_mfderiv_surjective {j c h : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (hh : sphericalEffectiveHeightPotential j c < h) (p : ActualSphericalEnergyMomentumLevel j h) :
    Surjective (mfderiv IP ((JR).prod JR) actualSphericalEnergyMomentum p.val) := by
  let q : MomentumLevel j := (actualEnergyMomentumNestedLevel j h p).val
  let g := (actualPendulumLevelHeightProduct hj q).1
  let x := originalLevelLocalCenter hj q
  let F := varyingMomentumAngle g
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F x
  let H : PendulumPhaseModel →L[ℝ] ℝ := mfderiv IP JR actualSphericalPendulumEnergy q.val
  let J : PendulumPhaseModel →L[ℝ] ℝ := mfderiv IP JR nativeAngularMomentum q.val
  have hx : F x = q.val := originalLevelLocalCenter_value hj q
  have hH : MDifferentiableAt IP JR actualSphericalPendulumEnergy q.val :=
    hx ▸ actualSphericalPendulumEnergy_mdifferentiableAt_angle g x
  have hJ : MDifferentiableAt IP JR nativeAngularMomentum q.val :=
    nativeAngularMomentum_contMDiff_native.contMDiffAt.mdifferentiableAt (by simp)
  have hJx : J.comp L = ContinuousLinearMap.snd ℝ PendulumAngularModel ℝ := by
    have he := (varyingMomentumAngle_native_differentials g x).2
    change (mfderiv IP JR nativeAngularMomentum (F x)).comp L = _ at he
    rw [hx] at he
    exact he
  have hv : J (L ((0,(0,0)),1)) = 1 :=
    congrArg (fun M : PendulumVaryingModel →L[ℝ] ℝ => M ((0,(0,0)),1)) hJx
  have hnot (a : ℝ) : H ≠ a • J := by
    intro he
    have heq := ((actualRelativeEquilibrium_iff_dH_eq_smul_dJ hj q a).mp he).2
    let r := actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection q)
    have hr : r.2 = 0 ∧ sphericalHeightPotentialSlope j r.1.val = 0 :=
      (actualReducedPendulumEquilibrium_coordinates hj (pendulumOrbitProjection q)).mp heq
    have hz : r.1.val = c := (sphericalHeightPotentialSlope_strictMono j hj).injOn
      r.1.property hc (hr.2.trans (sphericalHeightPotentialSlope_eq_zero_at_minimum j hc hm).symm)
    have hb := (actualHeightEnergy_bottom_level j hj hc hm r.1 r.2).mpr ⟨hz,hr.1⟩
    have he' : actualSphericalPendulumEnergy q.val = sphericalReducedHeightEnergy j r.1.val r.2 :=
      actualSphericalPendulumEnergy_descends_height_momentum hj q
    exact hh.ne ((congrArg Prod.fst p.property).symm.trans (he'.trans hb)).symm
  change Surjective
    (mfderiv IP ((JR).prod JR) (fun a : Phase => (actualSphericalPendulumEnergy a,nativeAngularMomentum a)) q.val)
  rw [mfderiv_prodMk hH hJ]
  exact independent_real_pair_surjective H J (L ((0,(0,0)),1)) hv hnot

#print axioms actualEnergyMomentumUpper_mfderiv_surjective
end CannasHarness.Smooth.Ch24HW18
