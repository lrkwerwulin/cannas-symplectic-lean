import CannasHarness.Chapter18PendulumLibrationTopology

/-! HW13(b), native rotation regime: exactly two connected compact circle
components, distinguished by the sign of angular momentum. These are native
T*S¹ circles; their angle-plane lifts are not compact curves. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumRotation
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumNativeStability Ch18PendulumNativeCritical
open Ch18PendulumLibration

local instance pendulumT2 : T2Space P := angularCylinderDiffeomorph.toHomeomorph.symm.t2Space

def rotationMomentum (h : ℝ) (z : Circle) : ℝ :=
  Real.sqrt (2*(h-1+(z:ℂ).re))
def positiveGraph (h : ℝ) (z : Circle) : P := fromCylinder (z,rotationMomentum h z)
def negativeGraph (h : ℝ) (z : Circle) : P := fromCylinder (z,-rotationMomentum h z)
def positiveLevel (h : ℝ) : Set P :=
  {p | p∈nativeLevel h ∧ 0<Ch18Simple.angularCovectorValue p}
def negativeLevel (h : ℝ) : Set P :=
  {p | p∈nativeLevel h ∧ Ch18Simple.angularCovectorValue p<0}

theorem native_energy_formula (p : P) :
    nativeEnergy p=Ch18Simple.angularCovectorValue p^2/2+(1-(p.proj:ℂ).re) := by
  have h := original_energy_fromCylinder (1 : ℝ) 1 (toCylinder p)
  norm_num only [one_pow,one_mul,mul_one] at h
  exact (congrArg nativeEnergy (fromCylinder_toCylinder p)).symm.trans h

theorem angularValue_fromCylinder (z : Circle) (v : ℝ) :
    Ch18Simple.angularCovectorValue (fromCylinder (z,v))=v :=
  congrArg Prod.snd (toCylinder_fromCylinder (z,v))

theorem rotationMomentum_properties {h : ℝ} (h2 : 2<h) (z : Circle) :
    0<rotationMomentum h z ∧ rotationMomentum h z^2=2*(h-1+(z:ℂ).re) := by
  have hpos : 0<2*(h-1+(z:ℂ).re) := by
    have hz := (circle_re_bounds z).1
    linarith
  exact ⟨Real.sqrt_pos.mpr hpos,Real.sq_sqrt hpos.le⟩

theorem positiveGraph_continuous (h : ℝ) : Continuous (positiveGraph h) :=
  fromCylinder_smooth.continuous.comp (continuous_id.prodMk
    (Real.continuous_sqrt.comp
      ((continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)).const_mul 2)))

theorem negativeGraph_continuous (h : ℝ) : Continuous (negativeGraph h) :=
  fromCylinder_smooth.continuous.comp (continuous_id.prodMk
    (Real.continuous_sqrt.comp
      ((continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)).const_mul 2)).neg)

theorem positiveGraph_mem {h : ℝ} (h2 : 2<h) (z : Circle) :
    positiveGraph h z∈positiveLevel h := by
  obtain ⟨hp,hsq⟩ := rotationMomentum_properties h2 z
  refine ⟨?_,?_⟩
  · change nativeEnergy (positiveGraph h z)=h
    rw [native_energy_formula,positiveGraph,angularValue_fromCylinder]
    change rotationMomentum h z^2/2+(1-(z:ℂ).re)=h
    nlinarith
  · exact (angularValue_fromCylinder z _).symm ▸ hp

theorem negativeGraph_mem {h : ℝ} (h2 : 2<h) (z : Circle) :
    negativeGraph h z∈negativeLevel h := by
  obtain ⟨hp,hsq⟩ := rotationMomentum_properties h2 z
  refine ⟨?_,?_⟩
  · change nativeEnergy (negativeGraph h z)=h
    rw [native_energy_formula,negativeGraph,angularValue_fromCylinder]
    change (-rotationMomentum h z)^2/2+(1-(z:ℂ).re)=h
    nlinarith
  · change Ch18Simple.angularCovectorValue (fromCylinder (z,-rotationMomentum h z))<0
    rw [angularValue_fromCylinder]
    linarith

theorem positiveGraph_injective (h : ℝ) : Function.Injective (positiveGraph h) := by
  intro z w hzw
  exact congrArg (fun p : P => p.proj) hzw

theorem negativeGraph_injective (h : ℝ) : Function.Injective (negativeGraph h) := by
  intro z w hzw
  exact congrArg (fun p : P => p.proj) hzw

theorem high_momentum_ne_zero {h : ℝ} (h2 : 2<h)
    (p : P) (hp : p∈nativeLevel h) : Ch18Simple.angularCovectorValue p≠0 := by
  intro hz
  have he := native_energy_formula p
  rw [hz] at he
  have hb := (circle_re_bounds p.proj).1
  change nativeEnergy p=h at hp
  nlinarith

theorem positiveGraph_surjects {h : ℝ} (h2 : 2<h)
    (p : P) (hp : p∈positiveLevel h) : positiveGraph h p.proj=p := by
  have he := native_energy_formula p
  have hs := (rotationMomentum_properties h2 p.proj).2
  have hsq : Ch18Simple.angularCovectorValue p^2=rotationMomentum h p.proj^2 := by
    have hH : nativeEnergy p=h := hp.1
    nlinarith
  have hc : Ch18Simple.angularCovectorValue p=rotationMomentum h p.proj :=
    (sq_eq_sq₀ hp.2.le (rotationMomentum_properties h2 p.proj).1.le).mp hsq
  change fromCylinder (p.proj,rotationMomentum h p.proj)=p
  rw [←hc]
  exact fromCylinder_toCylinder p

theorem negativeGraph_surjects {h : ℝ} (h2 : 2<h)
    (p : P) (hp : p∈negativeLevel h) : negativeGraph h p.proj=p := by
  have he := native_energy_formula p
  have hs := (rotationMomentum_properties h2 p.proj).2
  have hsq : (-Ch18Simple.angularCovectorValue p)^2=rotationMomentum h p.proj^2 := by
    have hH : nativeEnergy p=h := hp.1
    nlinarith
  have hc : -Ch18Simple.angularCovectorValue p=rotationMomentum h p.proj :=
    (sq_eq_sq₀ (by linarith [hp.2]) (rotationMomentum_properties h2 p.proj).1.le).mp hsq
  change fromCylinder (p.proj,-rotationMomentum h p.proj)=p
  rw [←hc,neg_neg]
  exact fromCylinder_toCylinder p

theorem positiveGraph_range {h : ℝ} (h2 : 2<h) : range (positiveGraph h)=positiveLevel h := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩;exact positiveGraph_mem h2 z
  · intro hp;exact ⟨p.proj,positiveGraph_surjects h2 p hp⟩

theorem negativeGraph_range {h : ℝ} (h2 : 2<h) : range (negativeGraph h)=negativeLevel h := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩;exact negativeGraph_mem h2 z
  · intro hp;exact ⟨p.proj,negativeGraph_surjects h2 p hp⟩

def positiveLevelHomeomorph (h : ℝ) (h2 : 2<h) : Circle ≃ₜ positiveLevel h :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z : Circle => (⟨positiveGraph h z,positiveGraph_mem h2 z⟩ : positiveLevel h))
      ⟨fun _ _ he => positiveGraph_injective h (congrArg Subtype.val he),
       fun p => ⟨p.val.proj,Subtype.ext (positiveGraph_surjects h2 p.val p.property)⟩⟩)
    ((positiveGraph_continuous h).subtype_mk _)

def negativeLevelHomeomorph (h : ℝ) (h2 : 2<h) : Circle ≃ₜ negativeLevel h :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z : Circle => (⟨negativeGraph h z,negativeGraph_mem h2 z⟩ : negativeLevel h))
      ⟨fun _ _ he => negativeGraph_injective h (congrArg Subtype.val he),
       fun p => ⟨p.val.proj,Subtype.ext (negativeGraph_surjects h2 p.val p.property)⟩⟩)
    ((negativeGraph_continuous h).subtype_mk _)

theorem highLevel_partition {h : ℝ} (h2 : 2<h) :
    nativeLevel h=positiveLevel h∪negativeLevel h ∧
      Disjoint (positiveLevel h) (negativeLevel h) := by
  constructor
  · ext p
    constructor
    · intro hp
      rcases lt_or_gt_of_ne (high_momentum_ne_zero h2 p hp) with hn|hp'
      · exact Or.inr ⟨hp,hn⟩
      · exact Or.inl ⟨hp,hp'⟩
    · rintro (hp|hp) <;> exact hp.1
  · apply Set.disjoint_left.mpr
    intro p hp hn
    linarith [hp.2,hn.2]

theorem highLevel_components_compact_connected {h : ℝ} (h2 : 2<h) :
    IsCompact (positiveLevel h) ∧ IsConnected (positiveLevel h) ∧
      IsCompact (negativeLevel h) ∧ IsConnected (negativeLevel h) := by
  rw [←positiveGraph_range h2,←negativeGraph_range h2]
  exact ⟨isCompact_range (positiveGraph_continuous h),isConnected_range (positiveGraph_continuous h),
    isCompact_range (negativeGraph_continuous h),isConnected_range (negativeGraph_continuous h)⟩

/-- Exact ambient native connected component, not merely a connected graph. -/
theorem positiveLevel_connectedComponent {h : ℝ} (h2 : 2<h)
    (p : P) (hp : p∈positiveLevel h) :
    connectedComponentIn (nativeLevel h) p=positiveLevel h := by
  apply Subset.antisymm
  · intro q hq
    have hc := isPreconnected_connectedComponentIn (F := nativeLevel h) (x := p)
    have hpos := hc.lt_of_ne angularCovectorValue_smooth.continuous.continuousOn
      (fun y hy => high_momentum_ne_zero h2 y (connectedComponentIn_subset _ _ hy))
      ⟨p,mem_connectedComponentIn hp.1,hp.2⟩ hq
    exact ⟨connectedComponentIn_subset _ _ hq,hpos⟩
  · exact (highLevel_components_compact_connected h2).2.1.2.subset_connectedComponentIn hp
      (fun _ hy => hy.1)

theorem negativeLevel_connectedComponent {h : ℝ} (h2 : 2<h)
    (p : P) (hp : p∈negativeLevel h) :
    connectedComponentIn (nativeLevel h) p=negativeLevel h := by
  apply Subset.antisymm
  · intro q hq
    have hc := isPreconnected_connectedComponentIn (F := nativeLevel h) (x := p)
    have hneg := hc.gt_of_ne angularCovectorValue_smooth.continuous.continuousOn
      (fun y hy => high_momentum_ne_zero h2 y (connectedComponentIn_subset _ _ hy))
      ⟨p,mem_connectedComponentIn hp.1,hp.2⟩ hq
    exact ⟨connectedComponentIn_subset _ _ hq,hneg⟩
  · exact (highLevel_components_compact_connected h2).2.2.2.2.subset_connectedComponentIn hp
      (fun _ hy => hy.1)

/-- These two nonempty disjoint circle graphs exhaust all components. -/
theorem highLevel_exact_two_components {h : ℝ} (h2 : 2<h) (p : P) (hp : p∈nativeLevel h) :
    connectedComponentIn (nativeLevel h) p=positiveLevel h ∨
      connectedComponentIn (nativeLevel h) p=negativeLevel h := by
  rw [(highLevel_partition h2).1] at hp
  rcases hp with hp|hp
  · exact Or.inl (positiveLevel_connectedComponent h2 p hp)
  · exact Or.inr (negativeLevel_connectedComponent h2 p hp)

theorem highLevel_full_base_projection {h : ℝ} (h2 : 2<h) :
    (fun p : P => p.proj) '' positiveLevel h=univ ∧
      (fun p : P => p.proj) '' negativeLevel h=univ := by
  constructor
  · apply Set.eq_univ_of_forall
    intro z
    exact ⟨positiveGraph h z,positiveGraph_mem h2 z,rfl⟩
  · apply Set.eq_univ_of_forall
    intro z
    exact ⟨negativeGraph h z,negativeGraph_mem h2 z,rfl⟩

#print axioms positiveLevelHomeomorph
#print axioms negativeLevelHomeomorph
#print axioms highLevel_partition
#print axioms highLevel_components_compact_connected
#print axioms positiveLevel_connectedComponent
#print axioms negativeLevel_connectedComponent
#print axioms highLevel_exact_two_components
#print axioms highLevel_full_base_projection
end CannasHarness.Smooth.Ch18PendulumRotation
