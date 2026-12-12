import CannasHarness.Chapter18PendulumNativeCritical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Homeomorph.Lemmas

/-! HW13(b), genuine native low regular-energy locus.
The printed source is about the angle plane; this module identifies the one
native libration circle in T*S¹ and never claims the false width<π clause. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumLibration
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumNativeStability Ch18PendulumNativeCritical

local instance pendulumT2 : T2Space P := angularCylinderDiffeomorph.toHomeomorph.symm.t2Space

abbrev nativeEnergy := Ch18Simple.pendulumEnergy 1 1
def nativeLevel (h : ℝ) : Set P := {p | nativeEnergy p = h}
abbrev Level (h : ℝ) := nativeLevel h

def radius (h : ℝ) : ℝ := Real.sqrt (h/2)
def lowAngle (h : ℝ) (u : Circle) : ℝ := 2*Real.arcsin (radius h*(u:ℂ).re)
def lowParam (h : ℝ) (u : Circle) : P :=
  angularCover (lowAngle h u,2*radius h*(u:ℂ).im)

theorem radius_properties {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    0<radius h ∧ radius h<1 ∧ radius h^2=h/2 := by
  have hp : 0<Real.sqrt (h/2) := Real.sqrt_pos.mpr (by linarith)
  have hs : Real.sqrt (h/2)^2=h/2 := Real.sq_sqrt (by linarith)
  exact ⟨hp,by unfold radius; nlinarith,hs⟩

theorem circle_coordinates (u : Circle) : (u:ℂ).re^2+(u:ℂ).im^2=1 := by
  have h := Circle.normSq_coe u
  change (u:ℂ).re*(u:ℂ).re+(u:ℂ).im*(u:ℂ).im=1 at h
  nlinarith

theorem circle_re_bounds (u : Circle) : -1≤(u:ℂ).re ∧ (u:ℂ).re≤1 := by
  have h : |(u:ℂ).re|≤1 := (Complex.abs_re_le_norm (u:ℂ)).trans_eq (Circle.norm_coe u)
  exact abs_le.mp h

theorem scaled_re_bounds {h : ℝ} (h0 : 0<h) (h2 : h<2) (u : Circle) :
    -1<radius h*(u:ℂ).re ∧ radius h*(u:ℂ).re<1 := by
  obtain ⟨hr,hr1,_⟩ := radius_properties h0 h2
  obtain ⟨hl,hu⟩ := circle_re_bounds u
  have hl' := mul_le_mul_of_nonneg_left hl hr.le
  have hu' := mul_le_mul_of_nonneg_left hu hr.le
  constructor <;> nlinarith

theorem lowAngle_mem {h : ℝ} (h0 : 0<h) (h2 : h<2) (u : Circle) :
    lowAngle h u ∈ Ioo (-Real.pi) Real.pi := by
  obtain ⟨hl,hu⟩ := scaled_re_bounds h0 h2 u
  have ha := Real.neg_pi_div_two_lt_arcsin.mpr hl
  have hb := Real.arcsin_lt_pi_div_two.mpr hu
  unfold lowAngle
  constructor <;> linarith

theorem lowAngle_continuous (h : ℝ) : Continuous (lowAngle h) :=
  (Real.continuous_arcsin.comp
    (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))).const_mul 2

theorem lowParam_continuous (h : ℝ) : Continuous (lowParam h) :=
  angularCover_smooth.continuous.comp
    ((lowAngle_continuous h).prodMk
      ((Complex.continuous_im.comp continuous_subtype_val).const_mul (2*radius h)))

theorem lowParam_energy {h : ℝ} (h0 : 0<h) (h2 : h<2) (u : Circle) :
    nativeEnergy (lowParam h u)=h := by
  obtain ⟨hr,_,hrsq⟩ := radius_properties h0 h2
  obtain ⟨hl,hu⟩ := scaled_re_bounds h0 h2 u
  have hs := Real.sin_arcsin hl.le hu.le
  have hi := Real.sin_sq_add_cos_sq (Real.arcsin (radius h*(u:ℂ).re))
  rw [hs] at hi
  have hn := congrArg (fun x : ℝ => 2*radius h^2*x) (circle_coordinates u)
  have he := original_energy_angularCover (1 : ℝ) 1
    ((lowAngle h u,2*radius h*(u:ℂ).im) : Plane)
  norm_num only [one_pow,one_mul,mul_one] at he
  apply he.trans
  change (2*radius h*(u:ℂ).im)^2/2+
    (1-Real.cos (2*Real.arcsin (radius h*(u:ℂ).re)))=h
  rw [Real.cos_two_mul]
  nlinarith

theorem lowParam_injective {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    Function.Injective (lowParam h) := by
  intro u v huv
  have hb := congrArg (fun p : P => p.proj) huv
  change Circle.exp (lowAngle h u)=Circle.exp (lowAngle h v) at hb
  have hau := lowAngle_mem h0 h2 u
  have hav := lowAngle_mem h0 h2 v
  have ha : lowAngle h u=lowAngle h v :=
    (Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by linarith))
      ⟨hau.1.le,hau.2⟩ ⟨hav.1.le,hav.2⟩ hb
  have hasin : Real.arcsin (radius h*(u:ℂ).re)=Real.arcsin (radius h*(v:ℂ).re) := by
    unfold lowAngle at ha;linarith
  obtain ⟨hul,huu⟩ := scaled_re_bounds h0 h2 u
  obtain ⟨hvl,hvu⟩ := scaled_re_bounds h0 h2 v
  have hre := Real.injOn_arcsin ⟨hul.le,huu.le⟩ ⟨hvl.le,hvu.le⟩ hasin
  have hp := congrArg (fun p : P => Ch18Simple.angularCovectorValue p) huv
  change Ch18Simple.angularCovectorValue (angularCover _) =
    Ch18Simple.angularCovectorValue (angularCover _) at hp
  rw [angularValue_angularCover,angularValue_angularCover] at hp
  have hr : 0<radius h := (radius_properties h0 h2).1
  apply Circle.ext
  apply Complex.ext
  · nlinarith
  · change 2*radius h*(u:ℂ).im=2*radius h*(v:ℂ).im at hp
    nlinarith

def circleOfCoordinates (x y : ℝ) (h : x^2+y^2=1) : Circle :=
  ⟨⟨x,y⟩,mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_def]
    change Real.sqrt (x*x+y*y)=1
    rw [←pow_two,←pow_two,h,Real.sqrt_one])⟩

theorem principal_lift (p : P) :
    angularCover (Complex.arg (p.proj:ℂ),Ch18Simple.angularCovectorValue p)=p := by
  change fromCylinder (Circle.exp (Complex.arg (p.proj:ℂ)),Ch18Simple.angularCovectorValue p)=p
  rw [Circle.exp_arg]
  exact fromCylinder_toCylinder p

/-- A point of every genuine low-energy level has a constructed unit-circle
parameter; neither level connectedness nor a circle model is assumed. -/
theorem lowParam_surjects_level {h : ℝ} (h0 : 0<h) (h2 : h<2)
    (p : P) (hp : p∈nativeLevel h) : ∃ u : Circle,lowParam h u=p := by
  let θ : ℝ := Complex.arg (p.proj:ℂ)
  let v : ℝ := Ch18Simple.angularCovectorValue p
  let r : ℝ := radius h
  have hr : 0<r := (radius_properties h0 h2).1
  have hrne : r≠0 := ne_of_gt hr
  have hrsq : r^2=h/2 := (radius_properties h0 h2).2.2
  have hθl : -Real.pi<θ := Complex.neg_pi_lt_arg _
  have hθu : θ≤Real.pi := Complex.arg_le_pi _
  have he : v^2/2+(1-Real.cos θ)=h := by
    have he := congrFun normalized_energy_cover ((θ,v) : Plane)
    change nativeEnergy (angularCover (θ,v))=energy (θ,v) at he
    rw [principal_lift] at he
    exact he.symm.trans hp
  have hc : Real.cos θ=1-2*Real.sin (θ/2)^2 := by
    have ha := Real.sin_sq_add_cos_sq (θ/2)
    have hb := Real.cos_two_mul (θ/2)
    rw [show 2*(θ/2)=θ by ring] at hb
    nlinarith
  have hxy : (Real.sin (θ/2)/r)^2+(v/(2*r))^2=1 := by
    field_simp
    nlinarith
  let u := circleOfCoordinates (Real.sin (θ/2)/r) (v/(2*r)) hxy
  refine ⟨u,?_⟩
  have hx : r*(u:ℂ).re=Real.sin (θ/2) := by
    change r*(Real.sin (θ/2)/r)=Real.sin (θ/2)
    field_simp
  have hy : 2*r*(u:ℂ).im=v := by
    change 2*r*(v/(2*r))=v
    field_simp
  have heq : (lowAngle h u,2*radius h*(u:ℂ).im)=((θ,v) : Plane) := by
    apply Prod.ext
    · change 2*Real.arcsin (r*(u:ℂ).re)=θ
      rw [hx,Real.arcsin_sin (by linarith) (by linarith)]
      ring
    · exact hy
  exact (congrArg angularCover heq).trans (principal_lift p)

theorem range_lowParam {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    range (lowParam h)=nativeLevel h := by
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    exact lowParam_energy h0 h2 u
  · exact lowParam_surjects_level h0 h2 p

def lowLevelMap (h : ℝ) (h0 : 0<h) (h2 : h<2) (u : Circle) : Level h :=
  ⟨lowParam h u,lowParam_energy h0 h2 u⟩

def lowLevelEquiv (h : ℝ) (h0 : 0<h) (h2 : h<2) : Circle ≃ Level h :=
  Equiv.ofBijective (lowLevelMap h h0 h2) ⟨by
    intro u v huv
    exact lowParam_injective h0 h2 (congrArg Subtype.val huv),by
    intro p
    obtain ⟨u,hu⟩ := lowParam_surjects_level h0 h2 p.val p.property
    exact ⟨u,Subtype.ext hu⟩⟩

/-- The low-energy native locus is genuinely homeomorphic to the unit circle. -/
def lowLevelHomeomorph (h : ℝ) (h0 : 0<h) (h2 : h<2) : Circle ≃ₜ Level h :=
  Continuous.homeoOfEquivCompactToT2
    (show Continuous (lowLevelEquiv h h0 h2) from (lowParam_continuous h).subtype_mk _)

theorem lowLevel_isCompact {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    IsCompact (nativeLevel h) := by
  rw [←range_lowParam h0 h2]
  exact isCompact_range (lowParam_continuous h)

theorem lowLevel_isConnected {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    IsConnected (nativeLevel h) := by
  rw [←range_lowParam h0 h2]
  exact isConnected_range (lowParam_continuous h)

/-- The exact connected component in the original ambient cotangent topology
is the entire low regular-energy locus. -/
theorem lowLevel_connectedComponent {h : ℝ} (h0 : 0<h) (h2 : h<2)
    (p : P) (hp : p∈nativeLevel h) :
    connectedComponentIn (nativeLevel h) p=nativeLevel h :=
  (lowLevel_isConnected h0 h2).2.connectedComponentIn hp

theorem native_level_regular {h : ℝ} (h0 : h≠0) (h2 : h≠2)
    (p : P) (hp : p∈nativeLevel h) :
    mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) nativeEnergy p≠0 := by
  intro hc
  rcases (original_critical_iff_two_points p).mp hc with rfl|rfl
  · exact h0 (hp.symm.trans original_critical_values.1)
  · exact h2 (hp.symm.trans original_critical_values.2)

#print axioms lowParam_energy
#print axioms lowParam_injective
#print axioms lowParam_surjects_level
#print axioms lowLevelHomeomorph
#print axioms lowLevel_isCompact
#print axioms lowLevel_isConnected
#print axioms lowLevel_connectedComponent
#print axioms native_level_regular
end CannasHarness.Smooth.Ch18PendulumLibration
