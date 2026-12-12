import CannasHarness.Chapter18PendulumNativeComplete
import CannasHarness.Chapter18PendulumStability

/-! Original HW13(c): genuine Lyapunov stability/instability on the native
cotangent bundle. The angular covering is an actual open map; all native
trajectories, not merely selected lifts, are controlled by native uniqueness. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumNativeStability
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumInstability

local instance pendulumT2 : T2Space P := angularCylinderDiffeomorph.toHomeomorph.symm.t2Space

def lowerPoint : P := angularCover (0,0)
def upperPoint : P := angularCover (Real.pi,0)

/-- Ordinary forward Lyapunov stability phrased in the original topology.
No metric or fabricated globally single-valued angle on T*S¹ is used. -/
def ForwardStableAt (p : P) : Prop :=
  ∀ U : Set P, U ∈ 𝓝 p →
    ∃ V : Set P, V ∈ 𝓝 p ∧
      ∀ β : ℝ → P,
        IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) β
          (hamiltonianVector Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1)) →
        β 0 ∈ V → ∀ t : ℝ, 0 ≤ t → β t ∈ U

theorem angularCover_isOpenMap : IsOpenMap angularCover := by
  change IsOpenMap (fromCylinder ∘ Prod.map Circle.exp (id : ℝ → ℝ))
  exact angularCylinderDiffeomorph.toHomeomorph.symm.isOpenMap.comp
    (Circle.isCoveringMap_exp.isOpenMap.prodMap (Homeomorph.refl ℝ).isOpenMap)

theorem angularValue_angularCover (x : Plane) :
    Ch18Simple.angularCovectorValue (angularCover x) = x.2 :=
  congrArg Prod.snd (toCylinder_fromCylinder (angularBase x,x.2))

theorem lower_native_equilibrium :
    hamiltonianVector Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1) lowerPoint = 0 := by
  have h := angularCover_hamiltonianVector ((0,0) : Plane)
  rw [Ch18PendulumStability.lower_native_equilibrium,map_zero] at h
  exact h.symm

theorem upper_native_equilibrium :
    hamiltonianVector Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1) upperPoint = 0 := by
  have h := angularCover_hamiltonianVector ((Real.pi,0) : Plane)
  rw [Ch18PendulumStability.upper_native_equilibrium,map_zero] at h
  exact h.symm

/-- Every native global trajectory sufficiently near the true lower
cotangent equilibrium remains in a prescribed original neighborhood. -/
theorem lower_equilibrium_forwardStable : ForwardStableAt lowerPoint := by
  intro U hU
  have hpre : angularCover ⁻¹' U ∈ 𝓝 ((0,0) : Plane) :=
    angularCover_smooth.continuous.continuousAt hU
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨δ,hδ,hall⟩ := Ch18PendulumStability.lower_equilibrium_forwardStable ε hε
  let V : Set P := angularCover '' ball ((0,0) : Plane) δ
  have hV : V ∈ 𝓝 lowerPoint :=
    (angularCover_isOpenMap _ isOpen_ball).mem_nhds
      ⟨((0,0) : Plane),mem_ball_self hδ,rfl⟩
  refine ⟨V,hV,?_⟩
  intro β hβ hβ0 t ht
  obtain ⟨x,hx,hxβ⟩ := hβ0
  obtain ⟨γ,hγ0,hγ⟩ := Ch18PendulumComplete.exists_global_hamiltonian_curve x
  have hcover := angularCover_integralCurve γ hγ
  have hinit : (angularCover ∘ γ) 0 = β 0 := (congrArg angularCover hγ0).trans hxβ
  have heq : (angularCover ∘ γ) = β :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless original_pendulum_section_C1
      hcover hβ hinit
  have hγδ : dist (γ 0) ((0,0) : Plane) < δ := by
    rw [hγ0]
    exact hx
  have hresult : angularCover (γ t) ∈ U := hεsub (hall γ hγ hγδ t ht)
  exact (congrFun heq t) ▸ hresult

/-- The original topology contains an explicit fixed escape neighborhood;
transported actual global separatrices start in every smaller neighborhood. -/
theorem upper_equilibrium_not_forwardStable : ¬ ForwardStableAt upperPoint := by
  intro hs
  let U : Set P := {p | Ch18Simple.angularCovectorValue p < 1}
  have hU : U ∈ 𝓝 upperPoint := by
    apply (isOpen_lt angularCovectorValue_smooth.continuous continuous_const).mem_nhds
    change Ch18Simple.angularCovectorValue (angularCover (Real.pi,0)) < 1
    rw [angularValue_angularCover]
    norm_num
  obtain ⟨V,hV,hall⟩ := hs U hU
  have hT : Tendsto (angularCover ∘ separatrix) atBot (𝓝 upperPoint) :=
    angularCover_smooth.continuous.continuousAt.tendsto.comp separatrix_tendsto_upper
  have hnear : ∀ᶠ s in atBot, angularCover (separatrix s) ∈ V := hT.eventually hV
  obtain ⟨s,hsclose,hsneg⟩ := (hnear.and (eventually_lt_atBot (0 : ℝ))).exists
  let β : ℝ → P := angularCover ∘ (fun t : ℝ => separatrix (t+s))
  have hβ : IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) β
      (hamiltonianVector Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1)) :=
    angularCover_integralCurve _ (separatrix_isMIntegralCurve.comp_add s)
  have hinit : β 0 ∈ V := by simpa only [β,Function.comp_apply,zero_add] using hsclose
  have hout := hall β hβ hinit (-s) (by linarith)
  change Ch18Simple.angularCovectorValue (angularCover (separatrix (-s+s))) < 1 at hout
  rw [neg_add_cancel,angularValue_angularCover,separatrix_zero] at hout
  norm_num at hout

theorem original_lower_stable_upper_unstable :
    ForwardStableAt lowerPoint ∧ ¬ ForwardStableAt upperPoint :=
  ⟨lower_equilibrium_forwardStable,upper_equilibrium_not_forwardStable⟩

#print axioms angularCover_isOpenMap
#print axioms lower_native_equilibrium
#print axioms upper_native_equilibrium
#print axioms lower_equilibrium_forwardStable
#print axioms upper_equilibrium_not_forwardStable
#print axioms original_lower_stable_upper_unstable
end CannasHarness.Smooth.Ch18PendulumNativeStability
