import CannasHarness.Chapter18PendulumCriticalTopology

/-! Actual native global homoclinic separatrices at energy2.
Both positive and negative momentum curves approach the true upper
equilibrium in both real time directions; no flow or endpoint premise. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumNativeHomoclinic
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumNativeStability Ch18PendulumNativeCritical
open Ch18PendulumLibration Ch18PendulumRotation Ch18PendulumCriticalTopology
open Ch18PendulumInstability

theorem separatrix_momentum_inverted (t : ℝ) :
    (separatrix t).2=4*Real.exp (-t)/(1+Real.exp (-t)^2) := by
  change 4*Real.exp t/(1+Real.exp t^2)=4*Real.exp (-t)/(1+Real.exp (-t)^2)
  rw [Real.exp_neg]
  have he : Real.exp t≠0 := Real.exp_ne_zero t
  have hp : 1+Real.exp t^2≠0 := by positivity
  field_simp
  ring

theorem separatrix_tendsto_threePi :
    Tendsto separatrix atTop (𝓝 ((3*Real.pi,0) : Plane)) := by
  have ha : Tendsto (fun t : ℝ => Real.arctan (Real.exp t)) atTop (𝓝 (Real.pi/2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp Real.tendsto_exp_atTop
  have hq : Tendsto (fun t : ℝ => Real.pi+4*Real.arctan (Real.exp t))
      atTop (𝓝 (3*Real.pi)) := by
    simpa only [show Real.pi+4*(Real.pi/2)=3*Real.pi by ring] using
      (ha.const_mul 4).const_add Real.pi
  have hc : ContinuousAt (fun x : ℝ => 4*x/(1+x^2)) 0 := by
    have hn : Continuous (fun x : ℝ => 4*x) := continuous_const.mul continuous_id
    have hd : Continuous (fun x : ℝ => 1+x^2) := continuous_const.add (continuous_id.pow 2)
    exact (hn.div hd (fun x => by positivity)).continuousAt
  have hv : Tendsto (fun t : ℝ => (separatrix t).2) atTop (𝓝 (0 : ℝ)) := by
    have he := hc.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
    convert he using 1
    · funext t
      exact separatrix_momentum_inverted t
    · norm_num
  exact hq.prodMk_nhds hv

def positiveNative : ℝ → P := angularCover ∘ separatrix
def negativeNative : ℝ → P := angularCover ∘ (fun t : ℝ => -separatrix t)

theorem positiveNative_integralCurve :
    IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) positiveNative
      (hamiltonianVector Ch18Simple.pendulumForm nativeEnergy) :=
  angularCover_integralCurve _ separatrix_isMIntegralCurve

theorem negative_coordinate_integralCurve :
    IsMIntegralCurve (I := 𝓘(ℝ,Plane)) (fun t : ℝ => -separatrix t)
      (hamiltonianVector planeSymplectic energy) := by
  intro t
  have hd := (separatrix_hasDerivAt t).neg
  have hv : -((separatrix t).2,-Real.sin (separatrix t).1) =
      ((-separatrix t).2,-Real.sin (-separatrix t).1) := by
    apply Prod.ext <;> simp
  rw [hv,←hamiltonianVector_eq] at hd
  exact hd.hasFDerivAt.hasMFDerivAt

theorem negativeNative_integralCurve :
    IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) negativeNative
      (hamiltonianVector Ch18Simple.pendulumForm nativeEnergy) :=
  angularCover_integralCurve _ negative_coordinate_integralCurve

theorem upper_lift_threePi : angularCover ((3*Real.pi,0) : Plane)=upperPoint :=
  angularCover_upper_class _ rfl 1 (by norm_num;ring)
theorem upper_lift_neg_pi : angularCover ((-Real.pi,0) : Plane)=upperPoint :=
  angularCover_upper_class _ rfl (-1) (by norm_num;ring)
theorem upper_lift_neg_threePi : angularCover ((-(3*Real.pi),0) : Plane)=upperPoint :=
  angularCover_upper_class _ rfl (-2) (by norm_num;ring)

theorem positiveNative_past :
    Tendsto positiveNative atBot (𝓝 upperPoint) :=
  angularCover_smooth.continuous.continuousAt.tendsto.comp separatrix_tendsto_upper

theorem positiveNative_future :
    Tendsto positiveNative atTop (𝓝 upperPoint) := by
  have h := angularCover_smooth.continuous.continuousAt.tendsto.comp separatrix_tendsto_threePi
  rw [upper_lift_threePi] at h
  exact h

theorem negativeNative_past :
    Tendsto negativeNative atBot (𝓝 upperPoint) := by
  have he : angularCover (-((Real.pi,0) : Plane))=upperPoint := by
    change angularCover ((-Real.pi,-(0:ℝ)) : Plane)=upperPoint
    rw [neg_zero]
    exact upper_lift_neg_pi
  have h := angularCover_smooth.continuous.continuousAt.tendsto.comp separatrix_tendsto_upper.neg
  rw [he] at h
  exact h

theorem negativeNative_future :
    Tendsto negativeNative atTop (𝓝 upperPoint) := by
  have he : angularCover (-((3*Real.pi,0) : Plane))=upperPoint := by
    change angularCover ((-(3*Real.pi),-(0:ℝ)) : Plane)=upperPoint
    rw [neg_zero]
    exact upper_lift_neg_threePi
  have h := angularCover_smooth.continuous.continuousAt.tendsto.comp separatrix_tendsto_threePi.neg
  rw [he] at h
  exact h

theorem positiveNative_energy_and_sign (t : ℝ) :
    nativeEnergy (positiveNative t)=2 ∧
      0<Ch18Simple.angularCovectorValue (positiveNative t) := by
  constructor
  · exact (congrFun normalized_energy_cover (separatrix t)).trans (separatrix_energy t)
  · rw [positiveNative,Function.comp_apply,angularValue_angularCover]
    change 0<4*Real.exp t/(1+Real.exp t^2)
    positivity

theorem negativeNative_energy_and_sign (t : ℝ) :
    nativeEnergy (negativeNative t)=2 ∧
      Ch18Simple.angularCovectorValue (negativeNative t)<0 := by
  constructor
  · have he := congrFun normalized_energy_cover (-separatrix t)
    have hn : energy (-separatrix t)=energy (separatrix t) := by simp [energy]
    exact he.trans (hn.trans (separatrix_energy t))
  · rw [negativeNative,Function.comp_apply,angularValue_angularCover]
    change -(4*Real.exp t/(1+Real.exp t^2))<0
    have hp : 0<4*Real.exp t/(1+Real.exp t^2) := by positivity
    linarith

/-- Nonstationary actual native homoclinic trajectories in both momentum
directions, with the same genuine upper equilibrium at both ends. -/
theorem actual_native_two_homoclinic_separatrices :
    IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) positiveNative
      (hamiltonianVector Ch18Simple.pendulumForm nativeEnergy) ∧
    IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) negativeNative
      (hamiltonianVector Ch18Simple.pendulumForm nativeEnergy) ∧
    Tendsto positiveNative atBot (𝓝 upperPoint) ∧
    Tendsto positiveNative atTop (𝓝 upperPoint) ∧
    Tendsto negativeNative atBot (𝓝 upperPoint) ∧
    Tendsto negativeNative atTop (𝓝 upperPoint) ∧
    (∀ t, nativeEnergy (positiveNative t)=2 ∧ 0<Ch18Simple.angularCovectorValue (positiveNative t)) ∧
    (∀ t, nativeEnergy (negativeNative t)=2 ∧ Ch18Simple.angularCovectorValue (negativeNative t)<0) :=
  ⟨positiveNative_integralCurve,negativeNative_integralCurve,
    positiveNative_past,positiveNative_future,negativeNative_past,negativeNative_future,
    positiveNative_energy_and_sign,negativeNative_energy_and_sign⟩

#print axioms separatrix_tendsto_threePi
#print axioms positiveNative_integralCurve
#print axioms negativeNative_integralCurve
#print axioms positiveNative_future
#print axioms negativeNative_past
#print axioms negativeNative_future
#print axioms actual_native_two_homoclinic_separatrices
end CannasHarness.Smooth.Ch18PendulumNativeHomoclinic
