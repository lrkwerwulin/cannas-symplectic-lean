import CannasHarness.Chapter18PendulumRotationTopology

/-! HW13(b), critical energy2 on the genuine native T*S¹.
Two embedded compact circles meet exactly at the actual upper equilibrium.
This is a singular separatrix incidence theorem, not a regular circle level. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumCriticalTopology
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumNativeStability Ch18PendulumNativeCritical
open Ch18PendulumLibration Ch18PendulumRotation

local instance pendulumT2 : T2Space P := angularCylinderDiffeomorph.toHomeomorph.symm.t2Space

def positiveCriticalLoop : Set P := range (positiveGraph 2)
def negativeCriticalLoop : Set P := range (negativeGraph 2)

theorem critical_momentum_squared (z : Circle) :
    rotationMomentum 2 z^2=2*(1+(z:ℂ).re) := by
  have hz : 0≤2*(2-1+(z:ℂ).re) := by linarith [(circle_re_bounds z).1]
  exact (Real.sq_sqrt hz).trans (by ring)

theorem positiveCriticalLoop_mem (z : Circle) :
    positiveGraph 2 z∈nativeLevel 2 ∧
      0≤Ch18Simple.angularCovectorValue (positiveGraph 2 z) := by
  constructor
  · change nativeEnergy (positiveGraph 2 z)=2
    rw [native_energy_formula,positiveGraph,angularValue_fromCylinder]
    change rotationMomentum 2 z^2/2+(1-(z:ℂ).re)=2
    nlinarith [critical_momentum_squared z]
  · change 0≤Ch18Simple.angularCovectorValue (fromCylinder (z,rotationMomentum 2 z))
    rw [angularValue_fromCylinder]
    exact Real.sqrt_nonneg _

theorem negativeCriticalLoop_mem (z : Circle) :
    negativeGraph 2 z∈nativeLevel 2 ∧
      Ch18Simple.angularCovectorValue (negativeGraph 2 z)≤0 := by
  constructor
  · change nativeEnergy (negativeGraph 2 z)=2
    rw [native_energy_formula,negativeGraph,angularValue_fromCylinder]
    change (-rotationMomentum 2 z)^2/2+(1-(z:ℂ).re)=2
    nlinarith [critical_momentum_squared z]
  · change Ch18Simple.angularCovectorValue (fromCylinder (z,-rotationMomentum 2 z))≤0
    rw [angularValue_fromCylinder]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)

theorem critical_zero_momentum_unique (p : P) (hp : p∈nativeLevel 2)
    (hz : Ch18Simple.angularCovectorValue p=0) : p=upperPoint := by
  have he := native_energy_formula p
  rw [hz] at he
  have hH : nativeEnergy p=2 := hp
  have hr : (p.proj:ℂ).re = -1 := by nlinarith
  have hi : (p.proj:ℂ).im=0 := by
    have hn := circle_coordinates p.proj
    rw [hr] at hn
    nlinarith
  have hu : (Circle.exp Real.pi:ℂ)=(-1:ℂ) := by
    rw [Circle.coe_exp,Complex.exp_pi_mul_I]
  have hbase : p.proj=Circle.exp Real.pi := by
    apply Circle.ext
    apply (Complex.ext (by simpa using hr) (by simpa using hi)).trans hu.symm
  apply angularCylinderEquiv.injective
  change (p.proj,Ch18Simple.angularCovectorValue p)=
    toCylinder (fromCylinder (Circle.exp Real.pi,0))
  rw [toCylinder_fromCylinder,hbase,hz]

theorem upper_in_both_critical_loops :
    upperPoint∈positiveCriticalLoop ∧ upperPoint∈negativeCriticalLoop := by
  have hm : rotationMomentum 2 (Circle.exp Real.pi)=0 := by
    unfold rotationMomentum
    rw [Circle.coe_exp,Complex.exp_pi_mul_I]
    norm_num
  constructor
  · refine ⟨Circle.exp Real.pi,?_⟩
    change fromCylinder (Circle.exp Real.pi,rotationMomentum 2 (Circle.exp Real.pi))=upperPoint
    rw [hm]
    rfl
  · refine ⟨Circle.exp Real.pi,?_⟩
    change fromCylinder (Circle.exp Real.pi,-rotationMomentum 2 (Circle.exp Real.pi))=upperPoint
    rw [hm,neg_zero]
    rfl

def positiveCriticalHomeomorph : Circle ≃ₜ positiveCriticalLoop :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun z : Circle => (⟨positiveGraph 2 z,⟨z,rfl⟩⟩ : positiveCriticalLoop))
      ⟨fun _ _ he => positiveGraph_injective 2 (congrArg Subtype.val he),
       fun p => by obtain ⟨z,hz⟩ := p.property;exact ⟨z,Subtype.ext hz⟩⟩)
    ((positiveGraph_continuous 2).subtype_mk _)

def negativeCriticalHomeomorph : Circle ≃ₜ negativeCriticalLoop :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun z : Circle => (⟨negativeGraph 2 z,⟨z,rfl⟩⟩ : negativeCriticalLoop))
      ⟨fun _ _ he => negativeGraph_injective 2 (congrArg Subtype.val he),
       fun p => by obtain ⟨z,hz⟩ := p.property;exact ⟨z,Subtype.ext hz⟩⟩)
    ((negativeGraph_continuous 2).subtype_mk _)

theorem criticalLevel_union :
    nativeLevel 2=positiveCriticalLoop∪negativeCriticalLoop := by
  ext p
  constructor
  · intro hp
    have he := native_energy_formula p
    have hs := critical_momentum_squared p.proj
    have hH : nativeEnergy p=2 := hp
    have hsq : Ch18Simple.angularCovectorValue p^2=rotationMomentum 2 p.proj^2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hc|hc
    · left
      refine ⟨p.proj,?_⟩
      change fromCylinder (p.proj,rotationMomentum 2 p.proj)=p
      rw [←hc]
      exact fromCylinder_toCylinder p
    · right
      refine ⟨p.proj,?_⟩
      change fromCylinder (p.proj,-rotationMomentum 2 p.proj)=p
      rw [←hc]
      exact fromCylinder_toCylinder p
  · rintro (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact (positiveCriticalLoop_mem z).1
    · exact (negativeCriticalLoop_mem z).1

/-- The two embedded circles meet at exactly the actual upper equilibrium. -/
theorem critical_loops_intersection :
    positiveCriticalLoop∩negativeCriticalLoop={upperPoint} := by
  ext p
  constructor
  · rintro ⟨⟨z,hz⟩,⟨w,hw⟩⟩
    have hpos : p∈nativeLevel 2 ∧ 0≤Ch18Simple.angularCovectorValue p :=
      hz ▸ positiveCriticalLoop_mem z
    have hneg : Ch18Simple.angularCovectorValue p≤0 :=
      hw ▸ (negativeCriticalLoop_mem w).2
    exact critical_zero_momentum_unique p hpos.1 (le_antisymm hneg hpos.2)
  · intro hp
    have he : p=upperPoint := hp
    exact he ▸ upper_in_both_critical_loops

theorem criticalLevel_compact_connected :
    IsCompact (nativeLevel 2) ∧ IsConnected (nativeLevel 2) := by
  have hcpos : IsCompact positiveCriticalLoop := isCompact_range (positiveGraph_continuous 2)
  have hcneg : IsCompact negativeCriticalLoop := isCompact_range (negativeGraph_continuous 2)
  have hspos : IsConnected positiveCriticalLoop := isConnected_range (positiveGraph_continuous 2)
  have hsneg : IsConnected negativeCriticalLoop := isConnected_range (negativeGraph_continuous 2)
  rw [criticalLevel_union]
  refine ⟨hcpos.union hcneg,⟨⟨upperPoint,Or.inl upper_in_both_critical_loops.1⟩,?_⟩⟩
  exact hspos.2.union upperPoint upper_in_both_critical_loops.1
    upper_in_both_critical_loops.2 hsneg.2

theorem criticalLevel_connectedComponent (p : P) (hp : p∈nativeLevel 2) :
    connectedComponentIn (nativeLevel 2) p=nativeLevel 2 :=
  criticalLevel_compact_connected.2.2.connectedComponentIn hp

theorem criticalLevel_only_singular_point (p : P) (hp : p∈nativeLevel 2) :
    mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) nativeEnergy p=0 ↔ p=upperPoint := by
  constructor
  · intro hc
    rcases (original_critical_iff_two_points p).mp hc with hl|hu
    · have hH : nativeEnergy p=2 := hp
      rw [hl] at hH
      have hzero : nativeEnergy lowerPoint=0 := original_critical_values.1
      linarith
    · exact hu
  · rintro rfl
    exact upper_critical

#print axioms positiveCriticalHomeomorph
#print axioms negativeCriticalHomeomorph
#print axioms criticalLevel_union
#print axioms critical_loops_intersection
#print axioms criticalLevel_compact_connected
#print axioms criticalLevel_connectedComponent
#print axioms criticalLevel_only_singular_point
end CannasHarness.Smooth.Ch18PendulumCriticalTopology
