import CannasHarness.Chapter18PendulumPlaneLibration
import CannasHarness.Chapter18PendulumRotationTopology

/-! Original HW13(b) high-energy angle-PLANE levels: two actual connected
components homeomorphic to ℝ with full unbounded angular projection.
They are not compact closed loops; the native quotient circles are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumPlaneRotation
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumNativeStability Ch18PendulumNativeCritical
open Ch18PendulumLibration Ch18PendulumRotation Ch18PendulumPlaneLibration

def positivePlane (h : ℝ) (θ : ℝ) : Plane :=
  (θ,rotationMomentum h (Circle.exp θ))
def negativePlane (h : ℝ) (θ : ℝ) : Plane :=
  (θ,-rotationMomentum h (Circle.exp θ))
def positivePlaneSet (h : ℝ) : Set Plane := {x | x∈planeLevel h ∧ 0<x.2}
def negativePlaneSet (h : ℝ) : Set Plane := {x | x∈planeLevel h ∧ x.2<0}

theorem rotationMomentum_continuous (h : ℝ) : Continuous (rotationMomentum h) :=
  Real.continuous_sqrt.comp
    ((continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)).const_mul 2)

theorem positivePlane_continuous (h : ℝ) : Continuous (positivePlane h) :=
  continuous_id.prodMk ((rotationMomentum_continuous h).comp Circle.exp.continuous)
theorem negativePlane_continuous (h : ℝ) : Continuous (negativePlane h) :=
  continuous_id.prodMk (((rotationMomentum_continuous h).comp Circle.exp.continuous).neg)

theorem positivePlane_mem {h : ℝ} (h2 : 2<h) (θ : ℝ) :
    positivePlane h θ∈positivePlaneSet h := by
  have hm := positiveGraph_mem h2 (Circle.exp θ)
  refine ⟨?_,(rotationMomentum_properties h2 _).1⟩
  have he := congrFun normalized_energy_cover (positivePlane h θ)
  change nativeEnergy (positiveGraph h (Circle.exp θ))=energy (positivePlane h θ) at he
  exact he.symm.trans hm.1

theorem negativePlane_mem {h : ℝ} (h2 : 2<h) (θ : ℝ) :
    negativePlane h θ∈negativePlaneSet h := by
  have hm := negativeGraph_mem h2 (Circle.exp θ)
  refine ⟨?_,by change -rotationMomentum h (Circle.exp θ)<0;linarith [(rotationMomentum_properties h2 (Circle.exp θ)).1]⟩
  have he := congrFun normalized_energy_cover (negativePlane h θ)
  change nativeEnergy (negativeGraph h (Circle.exp θ))=energy (negativePlane h θ) at he
  exact he.symm.trans hm.1

theorem plane_high_momentum_ne_zero {h : ℝ} (h2 : 2<h)
    (x : Plane) (hx : x∈planeLevel h) : x.2≠0 := by
  have hv := high_momentum_ne_zero h2 (angularCover x)
    ((congrFun normalized_energy_cover x).trans hx)
  rw [angularValue_angularCover] at hv
  exact hv

theorem positivePlane_reconstruct {h : ℝ} (h2 : 2<h)
    (x : Plane) (hx : x∈positivePlaneSet h) : positivePlane h x.1=x := by
  have hp : angularCover x∈positiveLevel h :=
    ⟨(congrFun normalized_energy_cover x).trans hx.1,by rw [angularValue_angularCover];exact hx.2⟩
  have he := positiveGraph_surjects h2 (angularCover x) hp
  have hv := congrArg (fun p : P => Ch18Simple.angularCovectorValue p) he
  change Ch18Simple.angularCovectorValue (fromCylinder (Circle.exp x.1,rotationMomentum h (Circle.exp x.1))) =
    Ch18Simple.angularCovectorValue (angularCover x) at hv
  rw [angularValue_fromCylinder,angularValue_angularCover] at hv
  exact Prod.ext rfl hv

theorem negativePlane_reconstruct {h : ℝ} (h2 : 2<h)
    (x : Plane) (hx : x∈negativePlaneSet h) : negativePlane h x.1=x := by
  have hp : angularCover x∈negativeLevel h :=
    ⟨(congrFun normalized_energy_cover x).trans hx.1,by rw [angularValue_angularCover];exact hx.2⟩
  have he := negativeGraph_surjects h2 (angularCover x) hp
  have hv := congrArg (fun p : P => Ch18Simple.angularCovectorValue p) he
  change Ch18Simple.angularCovectorValue (fromCylinder (Circle.exp x.1,-rotationMomentum h (Circle.exp x.1))) =
    Ch18Simple.angularCovectorValue (angularCover x) at hv
  rw [angularValue_fromCylinder,angularValue_angularCover] at hv
  exact Prod.ext rfl hv

theorem positivePlane_range {h : ℝ} (h2 : 2<h) : range (positivePlane h)=positivePlaneSet h := by
  ext x
  constructor
  · rintro ⟨θ,rfl⟩;exact positivePlane_mem h2 θ
  · intro hx;exact ⟨x.1,positivePlane_reconstruct h2 x hx⟩
theorem negativePlane_range {h : ℝ} (h2 : 2<h) : range (negativePlane h)=negativePlaneSet h := by
  ext x
  constructor
  · rintro ⟨θ,rfl⟩;exact negativePlane_mem h2 θ
  · intro hx;exact ⟨x.1,negativePlane_reconstruct h2 x hx⟩

def realGraphHomeomorph (f : ℝ → ℝ) (hf : Continuous f) :
    ℝ ≃ₜ range (fun θ : ℝ => (θ,f θ)) where
  toFun θ := ⟨(θ,f θ),⟨θ,rfl⟩⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨_,⟨θ,rfl⟩⟩ := p
    rfl
  continuous_toFun := (continuous_id.prodMk hf).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

def positivePlaneHomeomorph (h : ℝ) (h2 : 2<h) : ℝ ≃ₜ positivePlaneSet h :=
  (realGraphHomeomorph (fun θ => rotationMomentum h (Circle.exp θ))
    ((rotationMomentum_continuous h).comp Circle.exp.continuous)).trans
    (Homeomorph.setCongr (positivePlane_range h2))
def negativePlaneHomeomorph (h : ℝ) (h2 : 2<h) : ℝ ≃ₜ negativePlaneSet h :=
  (realGraphHomeomorph (fun θ => -rotationMomentum h (Circle.exp θ))
    (((rotationMomentum_continuous h).comp Circle.exp.continuous).neg)).trans
    (Homeomorph.setCongr (negativePlane_range h2))

theorem high_plane_partition {h : ℝ} (h2 : 2<h) :
    planeLevel h=positivePlaneSet h∪negativePlaneSet h ∧
      Disjoint (positivePlaneSet h) (negativePlaneSet h) := by
  constructor
  · ext x
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (plane_high_momentum_ne_zero h2 x hx) with hn|hp
      · exact Or.inr ⟨hx,hn⟩
      · exact Or.inl ⟨hx,hp⟩
    · rintro (hx|hx) <;> exact hx.1
  · apply Set.disjoint_left.mpr
    intro x hp hn
    linarith [hp.2,hn.2]

theorem high_plane_components_connected {h : ℝ} (h2 : 2<h) :
    IsConnected (positivePlaneSet h) ∧ IsConnected (negativePlaneSet h) := by
  rw [←positivePlane_range h2,←negativePlane_range h2]
  exact ⟨isConnected_range (positivePlane_continuous h),isConnected_range (negativePlane_continuous h)⟩

theorem positivePlane_connectedComponent {h : ℝ} (h2 : 2<h)
    (p : Plane) (hp : p∈positivePlaneSet h) :
    connectedComponentIn (planeLevel h) p=positivePlaneSet h := by
  apply Subset.antisymm
  · intro q hq
    have hc := isPreconnected_connectedComponentIn (F := planeLevel h) (x := p)
    have hpos := hc.lt_of_ne continuous_snd.continuousOn
      (fun y hy => plane_high_momentum_ne_zero h2 y (connectedComponentIn_subset _ _ hy))
      ⟨p,mem_connectedComponentIn hp.1,hp.2⟩ hq
    exact ⟨connectedComponentIn_subset _ _ hq,hpos⟩
  · exact (high_plane_components_connected h2).1.2.subset_connectedComponentIn hp (fun _ hy => hy.1)

theorem negativePlane_connectedComponent {h : ℝ} (h2 : 2<h)
    (p : Plane) (hp : p∈negativePlaneSet h) :
    connectedComponentIn (planeLevel h) p=negativePlaneSet h := by
  apply Subset.antisymm
  · intro q hq
    have hc := isPreconnected_connectedComponentIn (F := planeLevel h) (x := p)
    have hneg := hc.gt_of_ne continuous_snd.continuousOn
      (fun y hy => plane_high_momentum_ne_zero h2 y (connectedComponentIn_subset _ _ hy))
      ⟨p,mem_connectedComponentIn hp.1,hp.2⟩ hq
    exact ⟨connectedComponentIn_subset _ _ hq,hneg⟩
  · exact (high_plane_components_connected h2).2.2.subset_connectedComponentIn hp (fun _ hy => hy.1)

theorem high_plane_full_angular_projection {h : ℝ} (h2 : 2<h) :
    (@Prod.fst ℝ ℝ) '' positivePlaneSet h=univ ∧
      (@Prod.fst ℝ ℝ) '' negativePlaneSet h=univ := by
  constructor
  · apply Set.eq_univ_of_forall
    intro θ
    exact ⟨positivePlane h θ,positivePlane_mem h2 θ,rfl⟩
  · apply Set.eq_univ_of_forall
    intro θ
    exact ⟨negativePlane h θ,negativePlane_mem h2 θ,rfl⟩

theorem high_plane_components_not_compact {h : ℝ} (h2 : 2<h) :
    ¬IsCompact (positivePlaneSet h) ∧ ¬IsCompact (negativePlaneSet h) := by
  have hn : ¬IsCompact (univ : Set ℝ) := by
    intro hc
    obtain ⟨M,hM⟩ := hc.bddAbove
    have hh := hM (show M+1∈(univ : Set ℝ) from mem_univ _)
    linarith
  constructor
  · intro hc
    have he := hc.image continuous_fst
    rw [(high_plane_full_angular_projection h2).1] at he
    exact hn he
  · intro hc
    have he := hc.image continuous_fst
    rw [(high_plane_full_angular_projection h2).2] at he
    exact hn he

/-- Every high plane level component is one of the two noncompact real graphs. -/
theorem high_plane_component_classification {h : ℝ} (h2 : 2<h)
    (p : Plane) (hp : p∈planeLevel h) :
    connectedComponentIn (planeLevel h) p=positivePlaneSet h ∨
      connectedComponentIn (planeLevel h) p=negativePlaneSet h := by
  rw [(high_plane_partition h2).1] at hp
  rcases hp with hp|hp
  · exact Or.inl (positivePlane_connectedComponent h2 p hp)
  · exact Or.inr (negativePlane_connectedComponent h2 p hp)

#print axioms positivePlaneHomeomorph
#print axioms negativePlaneHomeomorph
#print axioms high_plane_partition
#print axioms positivePlane_connectedComponent
#print axioms negativePlane_connectedComponent
#print axioms high_plane_full_angular_projection
#print axioms high_plane_components_not_compact
#print axioms high_plane_component_classification
end CannasHarness.Smooth.Ch18PendulumPlaneRotation
