import CannasHarness.CodexAIGCChapter25NativeHopfProjection

/-! Smooth, free literal scalar multiplication on the established
sphere. It acts transitively on the fibers of the same projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

variable (n : ℕ)
local notation "A" => ReebSphereAmbient n
local notation "S" => ReebUnitSphere n
local notation "Iₛ" => 𝓡 (2*n+1)
local notation "Iₐ" => 𝓘(ℝ,A)
local notation "I𝕔" => 𝓘(ℝ,ℂ)
local instance dimSphereHopf : Fact (Module.finrank ℝ A = (2*n+1)+1) := ⟨by simp⟩
local instance dimCircleHopf : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp⟩

def hopfCircleAmbient (g : Circle) (p : A) : A :=
  (g : ℂ).re • p + (g : ℂ).im • quarterTurn n p

theorem complexCoordinates_hopfCircleAmbient (g : Circle) (p : A) :
    complexCoordinates n (hopfCircleAmbient n g p) = (g : ℂ) • complexCoordinates n p :=
  complexCoordinates_linearCombination n p (g : ℂ).re (g : ℂ).im

private theorem norm_sq_hopfCombination (p : A) (a b : ℝ) :
    ‖a • p + b • quarterTurn n p‖^2 = (a^2+b^2) * ‖p‖^2 := by
  have hp := inner_quarterTurn_self n p
  have hq : ⟪p,quarterTurn n p⟫_ℝ = 0 := by rw [real_inner_comm,hp]
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hq,hp,inner_quarterTurn_quarterTurn]
  ring

theorem hopfCircleAmbient_mem (g : Circle) (p : S) :
    hopfCircleAmbient n g p.val ∈ Metric.sphere (0 : A) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := norm_sq_hopfCombination n p.val (g : ℂ).re (g : ℂ).im
  have hg : ((g:ℂ).re)^2 + ((g:ℂ).im)^2 = 1 := by
    have hC := Circle.normSq_coe g
    rw [Complex.normSq_apply] at hC
    simpa only [pow_two] using hC
  rw [hg,mem_sphere_zero_iff_norm.mp p.property,one_pow,one_mul] at h
  have hn : ‖hopfCircleAmbient n g p.val‖^2 = 1 := h
  nlinarith only [hn,norm_nonneg (hopfCircleAmbient n g p.val)]

/-- Actual scalar action on the earlier real sphere, not a new
coordinate copy of that sphere. -/
def hopfCircleScale (g : Circle) (p : S) : S :=
  ⟨hopfCircleAmbient n g p.val,hopfCircleAmbient_mem n g p⟩

theorem hopfCircleScale_coords (g : Circle) (p : S) :
    complexCoordinates n (hopfCircleScale n g p).val = (g : ℂ) • complexCoordinates n p.val :=
  complexCoordinates_hopfCircleAmbient n g p.val

theorem hopfCircleScale_one (p : S) : hopfCircleScale n 1 p = p := by
  apply Subtype.ext
  apply complexCoordinates_injective n
  rw [hopfCircleScale_coords,Circle.coe_one,one_smul]

theorem hopfCircleScale_mul (g h : Circle) (p : S) :
    hopfCircleScale n (g*h) p = hopfCircleScale n g (hopfCircleScale n h p) := by
  apply Subtype.ext
  apply complexCoordinates_injective n
  rw [hopfCircleScale_coords,Circle.coe_mul,hopfCircleScale_coords,hopfCircleScale_coords,mul_smul]

@[reducible] def hopfCircleAction : MulAction Circle S where
  smul := hopfCircleScale n
  one_smul := hopfCircleScale_one n
  mul_smul := hopfCircleScale_mul n

theorem hopfCircleScale_projects (g : Circle) (p : S) :
    hopfProjectivization n (hopfCircleScale n g p) = hopfProjectivization n p := by
  unfold hopfProjectivization
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    ⟨(g : ℂ),(hopfCircleScale_coords n g p).symm⟩

theorem exists_hopfPivot (p : S) : ∃ i, complexCoordinates n p.val i ≠ 0 := by
  by_contra! h
  have hz : complexCoordinates n 0 = 0 := by
    funext i
    apply Complex.ext <;> rfl
  have he := complexCoordinates_injective n ((funext h).trans hz.symm)
  have hn := mem_sphere_zero_iff_norm.mp p.property
  rw [he,norm_zero] at hn
  norm_num at hn

theorem hopfCircleScale_free {g h : Circle} {p : S}
    (hEq : hopfCircleScale n g p = hopfCircleScale n h p) : g = h := by
  obtain ⟨i,hi⟩ := exists_hopfPivot n p
  have hd := congrArg (fun q : S ↦ complexCoordinates n q.val i) hEq
  change complexCoordinates n (hopfCircleScale n g p).val i =
    complexCoordinates n (hopfCircleScale n h p).val i at hd
  rw [hopfCircleScale_coords,hopfCircleScale_coords] at hd
  exact Circle.ext (mul_right_cancel₀ hi hd)

theorem hopfProjection_eq_iff_circleOrbit (p q : S) :
    hopfProjectivization n p = hopfProjectivization n q ↔ ∃ g : Circle, hopfCircleScale n g p = q := by
  constructor
  · intro h
    have hq : q ∈ hopfFiber n p :=
      (hopfFiber_eq_projectivization_fiber n p).symm.subset h.symm
    obtain ⟨a,b,hb⟩ := hq
    have hNorm := norm_sq_hopfCombination n p.val a b
    rw [← hb,mem_sphere_zero_iff_norm.mp q.property,mem_sphere_zero_iff_norm.mp p.property] at hNorm
    let z : ℂ := ⟨a,b⟩
    have hz : ‖z‖ = 1 := by
      have hs : ‖z‖^2 = 1 := by
        rw [Complex.sq_norm,Complex.normSq_apply]
        change a*a+b*b = 1
        nlinarith only [hNorm]
      nlinarith only [hs,norm_nonneg z]
    let g : Circle := ⟨z,mem_sphere_zero_iff_norm.2 hz⟩
    exact ⟨g,Subtype.ext hb.symm⟩
  · rintro ⟨g,rfl⟩
    exact (hopfCircleScale_projects n g p).symm

/-- Smoothness for the genuine scalar action in the pinned sphere
manifold structure, including the whole circle rather than a cut. -/
theorem hopfCircleScale_contMDiff :
    ContMDiff ((𝓡 1).prod Iₛ) Iₛ ∞ (fun z : Circle × S ↦ hopfCircleScale n z.1 z.2) := by
  let I := (𝓡 1).prod Iₛ
  have hg : ContMDiff I I𝕔 ∞ (fun z : Circle × S ↦ (z.1 : ℂ)) :=
    (contMDiff_coe_sphere (n := 1)).comp contMDiff_fst
  have hp : ContMDiff I Iₐ ∞ (fun z : Circle × S ↦ z.2.val) :=
    (contMDiff_coe_sphere (n := 2*n+1)).comp contMDiff_snd
  have hj := (quarterTurn n).contDiff.contMDiff.comp hp
  have ha := Complex.reCLM.contDiff.contMDiff.comp hg
  have hb := Complex.imCLM.contDiff.contMDiff.comp hg
  exact ((ha.smul hp).add (hb.smul hj)).codRestrict_sphere
    (fun z ↦ hopfCircleAmbient_mem n z.1 z.2)

theorem hopfCircleScale_continuous :
    Continuous (fun z : Circle × S ↦ hopfCircleScale n z.1 z.2) :=
  (hopfCircleScale_contMDiff n).continuous

end CannasHarness.Smooth.Ch25Hopf
