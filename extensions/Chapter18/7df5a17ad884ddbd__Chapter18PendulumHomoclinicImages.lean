import CannasHarness.Chapter18PendulumNativeHomoclinic

/-! Exact images and native uniqueness classification of critical-energy
homoclinics. This upgrades representative curves to the entire two punctured
branches and all global trajectories starting there. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumHomoclinicImages
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumNativeStability Ch18PendulumNativeCritical
open Ch18PendulumLibration Ch18PendulumRotation Ch18PendulumCriticalTopology
open Ch18PendulumInstability Ch18PendulumNativeHomoclinic

local instance pendulumT2 : T2Space P := angularCylinderDiffeomorph.toHomeomorph.symm.t2Space

theorem separatrix_angle_range :
    range (fun t : ℝ => (separatrix t).1)=Ioo Real.pi (3*Real.pi) := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    have hl := Real.arctan_pos.mpr (Real.exp_pos t)
    have hu := Real.arctan_lt_pi_div_two (Real.exp t)
    change Real.pi<Real.pi+4*Real.arctan (Real.exp t) ∧
      Real.pi+4*Real.arctan (Real.exp t)<3*Real.pi
    constructor <;> linarith
  · intro θ hθ
    have hL : Tendsto (fun t : ℝ => (separatrix t).1) atBot (𝓝 Real.pi) :=
      continuous_fst.continuousAt.tendsto.comp separatrix_tendsto_upper
    have hR : Tendsto (fun t : ℝ => (separatrix t).1) atTop (𝓝 (3*Real.pi)) :=
      continuous_fst.continuousAt.tendsto.comp separatrix_tendsto_threePi
    obtain ⟨a,ha⟩ := (hL.eventually (eventually_lt_nhds hθ.1)).exists
    obtain ⟨b,hb⟩ := (hR.eventually (eventually_gt_nhds hθ.2)).exists
    exact (isPreconnected_range separatrix_isMIntegralCurve.continuous.fst).Icc_subset
      ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨ha.le,hb.le⟩

theorem level2_nonzero_base_ne_upper (p : P) (hp : p∈nativeLevel 2)
    (hz : Ch18Simple.angularCovectorValue p≠0) : p.proj≠Circle.exp Real.pi := by
  intro hb
  have hr : (p.proj:ℂ).re = -1 := by
    rw [hb,Circle.coe_exp,Complex.exp_pi_mul_I]
    rfl
  have he := native_energy_formula p
  rw [hr] at he
  have hH : nativeEnergy p=2 := hp
  have hsq : Ch18Simple.angularCovectorValue p^2=0 := by nlinarith
  exact hz (sq_eq_zero_iff.mp hsq)

theorem level2_principal_arg_mem (p : P) (hp : p∈nativeLevel 2)
    (hz : Ch18Simple.angularCovectorValue p≠0) :
    Complex.arg (p.proj:ℂ)∈Ioo (-Real.pi) Real.pi := by
  refine ⟨Complex.neg_pi_lt_arg _,?_⟩
  by_contra! hn
  have he : Complex.arg (p.proj:ℂ)=Real.pi :=
    le_antisymm (Complex.arg_le_pi _) hn
  exact level2_nonzero_base_ne_upper p hp hz
    ((Circle.exp_arg p.proj).symm.trans (congrArg Circle.exp he))

theorem positive_level2_fiber_unique (p q : P)
    (hp : p∈positiveLevel 2) (hq : q∈positiveLevel 2) (hb : p.proj=q.proj) : p=q := by
  have he := native_energy_formula p
  have hf := native_energy_formula q
  rw [hb] at he
  have hpH : nativeEnergy p=2 := hp.1
  have hqH : nativeEnergy q=2 := hq.1
  have hs : Ch18Simple.angularCovectorValue p^2=Ch18Simple.angularCovectorValue q^2 := by nlinarith
  have hv := (sq_eq_sq₀ hp.2.le hq.2.le).mp hs
  apply angularCylinderEquiv.injective
  exact Prod.ext hb hv

theorem negative_level2_fiber_unique (p q : P)
    (hp : p∈negativeLevel 2) (hq : q∈negativeLevel 2) (hb : p.proj=q.proj) : p=q := by
  have he := native_energy_formula p
  have hf := native_energy_formula q
  rw [hb] at he
  have hpH : nativeEnergy p=2 := hp.1
  have hqH : nativeEnergy q=2 := hq.1
  have hs : (-Ch18Simple.angularCovectorValue p)^2=(-Ch18Simple.angularCovectorValue q)^2 := by nlinarith
  have hn := (sq_eq_sq₀ (by linarith [hp.2]) (by linarith [hq.2])).mp hs
  have hv : Ch18Simple.angularCovectorValue p=Ch18Simple.angularCovectorValue q := by linarith
  apply angularCylinderEquiv.injective
  exact Prod.ext hb hv

/-- Full positive branch, not merely an exhibited subcurve. -/
theorem positiveNative_range : range positiveNative=positiveLevel 2 := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact positiveNative_energy_and_sign t
  · intro hp
    have hθ := level2_principal_arg_mem p hp.1 (ne_of_gt hp.2)
    have ha : Complex.arg (p.proj:ℂ)+2*Real.pi∈Ioo Real.pi (3*Real.pi) := by
      constructor <;> linarith [hθ.1,hθ.2]
    obtain ⟨t,ht⟩ := separatrix_angle_range.symm ▸ ha
    change (separatrix t).1=Complex.arg (p.proj:ℂ)+2*Real.pi at ht
    have hb : (positiveNative t).proj=p.proj := by
      change Circle.exp (separatrix t).1=p.proj
      rw [ht,Circle.exp_add_two_pi]
      exact Circle.exp_arg p.proj
    exact ⟨t,positive_level2_fiber_unique _ p (positiveNative_energy_and_sign t) hp hb⟩

/-- Full negative branch, not merely an exhibited subcurve. -/
theorem negativeNative_range : range negativeNative=negativeLevel 2 := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact negativeNative_energy_and_sign t
  · intro hp
    have hθ := level2_principal_arg_mem p hp.1 (ne_of_lt hp.2)
    have ha : 2*Real.pi-Complex.arg (p.proj:ℂ)∈Ioo Real.pi (3*Real.pi) := by
      constructor <;> linarith [hθ.1,hθ.2]
    obtain ⟨t,ht⟩ := separatrix_angle_range.symm ▸ ha
    change (separatrix t).1=2*Real.pi-Complex.arg (p.proj:ℂ) at ht
    have hb : (negativeNative t).proj=p.proj := by
      change Circle.exp (-(separatrix t).1)=p.proj
      rw [ht,show -(2*Real.pi-Complex.arg (p.proj:ℂ)) =
        Complex.arg (p.proj:ℂ)-2*Real.pi by ring,Circle.exp_sub_two_pi]
      exact Circle.exp_arg p.proj
    exact ⟨t,negative_level2_fiber_unique _ p (negativeNative_energy_and_sign t) hp hb⟩

theorem positiveLevel_two_eq_punctured_loop :
    positiveLevel 2=positiveCriticalLoop\{upperPoint} := by
  ext p
  constructor
  · intro hp
    have hU : p≠upperPoint := by
      intro he
      have hv : Ch18Simple.angularCovectorValue upperPoint=0 :=
        angularValue_angularCover ((Real.pi,0) : Plane)
      have hpos := hp.2
      rw [he,hv] at hpos
      linarith
    refine ⟨?_,hU⟩
    have hc : p∈positiveCriticalLoop∪negativeCriticalLoop := criticalLevel_union ▸ hp.1
    rcases hc with hc|hc
    · exact hc
    · obtain ⟨z,hz⟩ := hc
      have hn : Ch18Simple.angularCovectorValue p≤0 := hz ▸ (negativeCriticalLoop_mem z).2
      linarith [hp.2]
  · rintro ⟨⟨z,hz⟩,hne⟩
    have hp : p∈nativeLevel 2 ∧ 0≤Ch18Simple.angularCovectorValue p := hz ▸ positiveCriticalLoop_mem z
    refine ⟨hp.1,?_⟩
    have hv : Ch18Simple.angularCovectorValue p≠0 :=
      fun hv => hne (critical_zero_momentum_unique p hp.1 hv)
    exact lt_of_le_of_ne hp.2 hv.symm

theorem negativeLevel_two_eq_punctured_loop :
    negativeLevel 2=negativeCriticalLoop\{upperPoint} := by
  ext p
  constructor
  · intro hp
    have hU : p≠upperPoint := by
      intro he
      have hv : Ch18Simple.angularCovectorValue upperPoint=0 :=
        angularValue_angularCover ((Real.pi,0) : Plane)
      have hneg := hp.2
      rw [he,hv] at hneg
      linarith
    refine ⟨?_,hU⟩
    have hc : p∈positiveCriticalLoop∪negativeCriticalLoop := criticalLevel_union ▸ hp.1
    rcases hc with hc|hc
    · obtain ⟨z,hz⟩ := hc
      have hn : 0≤Ch18Simple.angularCovectorValue p := hz ▸ (positiveCriticalLoop_mem z).2
      linarith [hp.2]
    · exact hc
  · rintro ⟨⟨z,hz⟩,hne⟩
    have hp : p∈nativeLevel 2 ∧ Ch18Simple.angularCovectorValue p≤0 := hz ▸ negativeCriticalLoop_mem z
    refine ⟨hp.1,?_⟩
    have hv : Ch18Simple.angularCovectorValue p≠0 :=
      fun hv => hne (critical_zero_momentum_unique p hp.1 hv)
    exact lt_of_le_of_ne hp.2 hv

theorem exact_native_homoclinic_images :
    range positiveNative=positiveCriticalLoop\{upperPoint} ∧
      range negativeNative=negativeCriticalLoop\{upperPoint} :=
  ⟨positiveNative_range.trans positiveLevel_two_eq_punctured_loop,
    negativeNative_range.trans negativeLevel_two_eq_punctured_loop⟩

/-- Every actual global positive-branch trajectory is a real time translate
of the explicit complete native homoclinic, by native uniqueness. -/
theorem positive_trajectories_all_time_translates (β : ℝ → P)
    (hβ : IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) β
      (hamiltonianVector Ch18Simple.pendulumForm nativeEnergy))
    (h0 : β 0∈positiveLevel 2) :
    ∃ s : ℝ, β=(fun t : ℝ => positiveNative (t+s)) := by
  obtain ⟨s,hs⟩ := positiveNative_range.symm ▸ h0
  refine ⟨s,?_⟩
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ)) original_pendulum_section_C1
    hβ (positiveNative_integralCurve.comp_add s) (by simpa only [zero_add] using hs.symm)

theorem negative_trajectories_all_time_translates (β : ℝ → P)
    (hβ : IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) β
      (hamiltonianVector Ch18Simple.pendulumForm nativeEnergy))
    (h0 : β 0∈negativeLevel 2) :
    ∃ s : ℝ, β=(fun t : ℝ => negativeNative (t+s)) := by
  obtain ⟨s,hs⟩ := negativeNative_range.symm ▸ h0
  refine ⟨s,?_⟩
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ)) original_pendulum_section_C1
    hβ (negativeNative_integralCurve.comp_add s) (by simpa only [zero_add] using hs.symm)

#print axioms separatrix_angle_range
#print axioms positiveNative_range
#print axioms negativeNative_range
#print axioms exact_native_homoclinic_images
#print axioms positive_trajectories_all_time_translates
#print axioms negative_trajectories_all_time_translates
end CannasHarness.Smooth.Ch18PendulumHomoclinicImages
