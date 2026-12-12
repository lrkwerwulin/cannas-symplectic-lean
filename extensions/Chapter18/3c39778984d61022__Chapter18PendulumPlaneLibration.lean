import CannasHarness.Chapter18PendulumAngularWidth

/-! Literal angle-plane libration lifts in HW13(b).
The actual connected components are integer-indexed compact circles; each
has exactly the stated translated angular interval. The strict π bound is
kept separate and is not silently restored as a literal original claim. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumPlaneLibration
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumNativeStability Ch18PendulumNativeCritical
open Ch18PendulumLibration Ch18PendulumAngularWidth

def planeLevel (h : ℝ) : Set Plane := {x | energy x=h}
def liftedOval (h : ℝ) (k : ℤ) (u : Circle) : Plane :=
  ((k:ℝ)*(2*Real.pi)+lowAngle h u,2*radius h*(u:ℂ).im)
def ovalSet (h : ℝ) (k : ℤ) : Set Plane := range (liftedOval h k)
def ovalStrip (k : ℤ) : Set Plane :=
  {x | (k:ℝ)*(2*Real.pi)-Real.pi<x.1 ∧ x.1<(k:ℝ)*(2*Real.pi)+Real.pi}

theorem cover_liftedOval (h : ℝ) (k : ℤ) (u : Circle) :
    angularCover (liftedOval h k u)=lowParam h u := by
  change fromCylinder (Circle.exp ((k:ℝ)*(2*Real.pi)+lowAngle h u),_) =
    fromCylinder (Circle.exp (lowAngle h u),_)
  rw [Circle.exp_add,Circle.exp_int_mul_two_pi,one_mul]
  rfl

theorem liftedOval_continuous (h : ℝ) (k : ℤ) : Continuous (liftedOval h k) :=
  ((lowAngle_continuous h).const_add _).prodMk
    ((Complex.continuous_im.comp continuous_subtype_val).const_mul (2*radius h))

theorem liftedOval_energy {h : ℝ} (h0 : 0<h) (h2 : h<2) (k : ℤ) (u : Circle) :
    energy (liftedOval h k u)=h := by
  have he := congrFun normalized_energy_cover (liftedOval h k u)
  change nativeEnergy (angularCover (liftedOval h k u))=energy (liftedOval h k u) at he
  rw [cover_liftedOval] at he
  exact he.symm.trans (lowParam_energy h0 h2 u)

theorem liftedOval_injective {h : ℝ} (h0 : 0<h) (h2 : h<2) (k : ℤ) :
    Function.Injective (liftedOval h k) := by
  intro u v huv
  apply lowParam_injective h0 h2
  have he := congrArg angularCover huv
  rw [cover_liftedOval,cover_liftedOval] at he
  exact he

def ovalHomeomorph (h : ℝ) (h0 : 0<h) (h2 : h<2) (k : ℤ) : Circle ≃ₜ ovalSet h k :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun u : Circle => (⟨liftedOval h k u,⟨u,rfl⟩⟩ : ovalSet h k))
      ⟨fun _ _ he => liftedOval_injective h0 h2 k (congrArg Subtype.val he),
       fun p => by obtain ⟨u,hu⟩ := p.property;exact ⟨u,Subtype.ext hu⟩⟩)
    ((liftedOval_continuous h k).subtype_mk _)

theorem ovalSet_compact_connected {h : ℝ} (_h0 : 0<h) (_h2 : h<2) (k : ℤ) :
    IsCompact (ovalSet h k) ∧ IsConnected (ovalSet h k) := by
  exact ⟨isCompact_range (liftedOval_continuous h k),isConnected_range (liftedOval_continuous h k)⟩

theorem ovalSet_subset_level {h : ℝ} (h0 : 0<h) (h2 : h<2) (k : ℤ) :
    ovalSet h k⊆planeLevel h := by
  rintro _ ⟨u,rfl⟩
  exact liftedOval_energy h0 h2 k u

/-- Every actual low-energy point has an integer-indexed oval representative. -/
theorem exists_liftedOval_rep {h : ℝ} (h0 : 0<h) (h2 : h<2)
    (x : Plane) (hx : x∈planeLevel h) :
    ∃ k : ℤ,∃ u : Circle,liftedOval h k u=x := by
  have hp : angularCover x∈nativeLevel h :=
    (congrFun normalized_energy_cover x).trans hx
  obtain ⟨u,hu⟩ := lowParam_surjects_level h0 h2 (angularCover x) hp
  have hb := congrArg (fun p : P => p.proj) hu
  change Circle.exp (lowAngle h u)=Circle.exp x.1 at hb
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp hb.symm
  have hv := congrArg (fun p : P => Ch18Simple.angularCovectorValue p) hu
  change Ch18Simple.angularCovectorValue (angularCover (lowAngle h u,2*radius h*(u:ℂ).im)) =
    Ch18Simple.angularCovectorValue (angularCover x) at hv
  rw [angularValue_angularCover,angularValue_angularCover] at hv
  refine ⟨k,u,?_⟩
  apply Prod.ext
  · change (k:ℝ)*(2*Real.pi)+lowAngle h u=x.1
    linarith
  · exact hv

theorem planeLevel_eq_iUnion_ovals {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    planeLevel h=⋃ k : ℤ,ovalSet h k := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,u,hu⟩ := exists_liftedOval_rep h0 h2 x hx
    exact mem_iUnion.mpr ⟨k,⟨u,hu⟩⟩
  · intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact ovalSet_subset_level h0 h2 k hk

theorem ovalSet_subset_strip {h : ℝ} (h0 : 0<h) (h2 : h<2) (k : ℤ) :
    ovalSet h k⊆ovalStrip k := by
  rintro _ ⟨u,rfl⟩
  have ha := lowAngle_mem h0 h2 u
  change (k:ℝ)*(2*Real.pi)-Real.pi<(k:ℝ)*(2*Real.pi)+lowAngle h u ∧
    (k:ℝ)*(2*Real.pi)+lowAngle h u<(k:ℝ)*(2*Real.pi)+Real.pi
  constructor <;> linarith [ha.1,ha.2]

theorem strip_index_unique {k m : ℤ} {x : Plane}
    (hk : x∈ovalStrip k) (hm : x∈ovalStrip m) : k=m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkm|hmk
  · have hi : (k:ℝ)+1≤(m:ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hkm)
    have hc := mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ)≤2*Real.pi)
    change (k:ℝ)*(2*Real.pi)-Real.pi<x.1 ∧ x.1<(k:ℝ)*(2*Real.pi)+Real.pi at hk
    change (m:ℝ)*(2*Real.pi)-Real.pi<x.1 ∧ x.1<(m:ℝ)*(2*Real.pi)+Real.pi at hm
    nlinarith [hk.2,hm.1]
  · have hi : (m:ℝ)+1≤(k:ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hmk)
    have hc := mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ)≤2*Real.pi)
    change (k:ℝ)*(2*Real.pi)-Real.pi<x.1 ∧ x.1<(k:ℝ)*(2*Real.pi)+Real.pi at hk
    change (m:ℝ)*(2*Real.pi)-Real.pi<x.1 ∧ x.1<(m:ℝ)*(2*Real.pi)+Real.pi at hm
    nlinarith [hm.2,hk.1]

theorem ovalSet_iff_strip {h : ℝ} (h0 : 0<h) (h2 : h<2) (k : ℤ)
    (x : Plane) (hx : x∈planeLevel h) :
    x∈ovalSet h k ↔ x∈ovalStrip k := by
  constructor
  · intro hs
    exact ovalSet_subset_strip h0 h2 k hs
  · intro hs
    obtain ⟨m,u,hu⟩ := exists_liftedOval_rep h0 h2 x hx
    have hm : x∈ovalSet h m := ⟨u,hu⟩
    have heq := strip_index_unique hs (ovalSet_subset_strip h0 h2 m hm)
    exact heq.symm ▸ hm

theorem ovalSets_pairwise_disjoint {h : ℝ} (h0 : 0<h) (h2 : h<2)
    {k m : ℤ} (hkm : k≠m) : Disjoint (ovalSet h k) (ovalSet h m) := by
  apply Set.disjoint_left.mpr
  intro x hk hm
  exact hkm (strip_index_unique (ovalSet_subset_strip h0 h2 k hk)
    (ovalSet_subset_strip h0 h2 m hm))

theorem planeLevel_avoids_strip_boundaries {h : ℝ} (h2 : h<2)
    (k : ℤ) (x : Plane) (hx : x∈planeLevel h) :
    x.1≠(k:ℝ)*(2*Real.pi)-Real.pi ∧ x.1≠(k:ℝ)*(2*Real.pi)+Real.pi := by
  have he : x.2^2/2+(1-Real.cos x.1)=h := hx
  constructor
  · intro hθ
    rw [hθ,Real.cos_int_mul_two_pi_sub_pi] at he
    nlinarith [sq_nonneg x.2]
  · intro hθ
    rw [hθ,Real.cos_int_mul_two_pi_add_pi] at he
    nlinarith [sq_nonneg x.2]

/-- Exact ambient connected components of the original angle-plane locus. -/
theorem ovalSet_connectedComponent {h : ℝ} (h0 : 0<h) (h2 : h<2)
    (k : ℤ) (p : Plane) (hp : p∈ovalSet h k) :
    connectedComponentIn (planeLevel h) p=ovalSet h k := by
  have hpL := ovalSet_subset_level h0 h2 k hp
  have hpS := ovalSet_subset_strip h0 h2 k hp
  apply Subset.antisymm
  · intro q hq
    have hc := isPreconnected_connectedComponentIn (F := planeLevel h) (x := p)
    have hl := hc.lt_of_ne continuous_fst.continuousOn
      (fun y hy => (planeLevel_avoids_strip_boundaries h2 k y
        (connectedComponentIn_subset _ _ hy)).1)
      ⟨p,mem_connectedComponentIn hpL,hpS.1⟩ hq
    have hu := hc.gt_of_ne continuous_fst.continuousOn
      (fun y hy => (planeLevel_avoids_strip_boundaries h2 k y
        (connectedComponentIn_subset _ _ hy)).2)
      ⟨p,mem_connectedComponentIn hpL,hpS.2⟩ hq
    exact (ovalSet_iff_strip h0 h2 k q (connectedComponentIn_subset _ _ hq)).mpr ⟨hl,hu⟩
  · exact (ovalSet_compact_connected h0 h2 k).2.2.subset_connectedComponentIn hp
      (ovalSet_subset_level h0 h2 k)

theorem translated_interval_image (a b c : ℝ) :
    (fun t : ℝ => c+t) '' Icc a b=Icc (c+a) (c+b) := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    constructor <;> linarith [hx.1,hx.2]
  · intro ht
    refine ⟨t-c,⟨by linarith [ht.1],by linarith [ht.2]⟩,by ring⟩

theorem oval_exact_angular_projection {h : ℝ} (h0 : 0<h) (h2 : h<2) (k : ℤ) :
    (@Prod.fst ℝ ℝ) '' ovalSet h k =
      Icc ((k:ℝ)*(2*Real.pi)-amplitude h) ((k:ℝ)*(2*Real.pi)+amplitude h) := by
  calc
    _ = range (fun u : Circle => (k:ℝ)*(2*Real.pi)+lowAngle h u) :=
      (Set.range_comp' (@Prod.fst ℝ ℝ) (liftedOval h k)).symm
    _ = (fun t : ℝ => (k:ℝ)*(2*Real.pi)+t) '' range (lowAngle h) :=
      Set.range_comp' _ _
    _ = _ := by
      rw [range_lowAngle h0 h2,translated_interval_image]
      simp only [sub_eq_add_neg]

/-- True original closed-oval conclusion together with the separately repaired
exact width. This does NOT reassert the printed false universal π bound. -/
theorem low_plane_component_classification {h : ℝ} (h0 : 0<h) (h2 : h<2)
    (p : Plane) (hp : p∈planeLevel h) :
    ∃ k : ℤ, connectedComponentIn (planeLevel h) p=ovalSet h k ∧
      IsCompact (ovalSet h k) ∧ IsConnected (ovalSet h k) ∧
      (@Prod.fst ℝ ℝ) '' ovalSet h k =
        Icc ((k:ℝ)*(2*Real.pi)-amplitude h) ((k:ℝ)*(2*Real.pi)+amplitude h) := by
  obtain ⟨k,u,hu⟩ := exists_liftedOval_rep h0 h2 p hp
  have hpk : p∈ovalSet h k := ⟨u,hu⟩
  exact ⟨k,ovalSet_connectedComponent h0 h2 k p hpk,
    (ovalSet_compact_connected h0 h2 k).1,(ovalSet_compact_connected h0 h2 k).2,
    oval_exact_angular_projection h0 h2 k⟩

#print axioms ovalHomeomorph
#print axioms planeLevel_eq_iUnion_ovals
#print axioms ovalSets_pairwise_disjoint
#print axioms ovalSet_connectedComponent
#print axioms oval_exact_angular_projection
#print axioms low_plane_component_classification
end CannasHarness.Smooth.Ch18PendulumPlaneLibration
