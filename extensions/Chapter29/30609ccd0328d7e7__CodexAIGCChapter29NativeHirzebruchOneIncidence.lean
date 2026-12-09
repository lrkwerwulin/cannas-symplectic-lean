import CannasHarness.CodexAIGCChapter29NativeHirzebruchNormalizedQuotient
import CannasHarness.CodexAIGCChapter29NativeHirzebruchTwist

/-! Homework 22.3(a), n=1 (frozen Chapter 29, p198:b002).
The actual incidence locus in CP² × CP¹, with homogeneous equation xt=ys.
The two normalized spheres give the representative ([u₁v₀:u₁v₁:u₀],[v₀:v₁]).
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

open Set Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology
local notation "P₂" => HopfProjective 2
local notation "P₁" => HopfProjective 1

/-- The equation is tested on the genuine projective representatives. -/
def hirzOneIncidence (p : P₂ × P₁) : Prop :=
  p.1.rep 0 * p.2.rep 1 = p.1.rep 1 * p.2.rep 0

abbrev HirzOneIncidence := {p : P₂ × P₁ // hirzOneIncidence p}

theorem hirzOneIncidence_mk_iff (x : HopfCoords 2) (v : HopfCoords 1)
    (hx : x ≠ 0) (hv : v ≠ 0) :
    hirzOneIncidence (Projectivization.mk ℂ x hx,Projectivization.mk ℂ v hv) ↔
      x 0 * v 1 = x 1 * v 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  obtain ⟨b,hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (Projectivization.mk ℂ x hx).rep 0 * (Projectivization.mk ℂ v hv).rep 1 =
    (Projectivization.mk ℂ x hx).rep 1 * (Projectivization.mk ℂ v hv).rep 0 ↔ _
  rw [← ha,← hb]
  change ((a:ℂ)*x 0)*((b:ℂ)*v 1) = ((a:ℂ)*x 1)*((b:ℂ)*v 0) ↔ _
  rw [show ((a:ℂ)*x 0)*((b:ℂ)*v 1) = ((a:ℂ)*(b:ℂ))*(x 0*v 1) by ring,
      show ((a:ℂ)*x 1)*((b:ℂ)*v 0) = ((a:ℂ)*(b:ℂ))*(x 1*v 0) by ring]
  exact mul_right_inj' (mul_ne_zero a.ne_zero b.ne_zero)

theorem hirzOne_unit_coord_nonzero (s : ReebUnitSphere 1) :
    hopfCoord0 s ≠ 0 ∨ hopfCoord1 s ≠ 0 := by
  by_contra! h
  have H := hopfUnitNormSq s
  change Complex.normSq (hopfCoord0 s) + Complex.normSq (hopfCoord1 s) = 1 at H
  simp [h.1,h.2] at H

def hirzOneTriple (z : HirzSpheres) : HopfCoords 2 :=
  ![hopfCoord1 z.1 * hopfCoord0 z.2,hopfCoord1 z.1 * hopfCoord1 z.2,hopfCoord0 z.1]

theorem hirzOneTriple_ne_zero (z : HirzSpheres) : hirzOneTriple z ≠ 0 := by
  intro h
  have h₀ : hopfCoord1 z.1 * hopfCoord0 z.2 = 0 := congrFun h (0 : Fin 3)
  have h₁ : hopfCoord1 z.1 * hopfCoord1 z.2 = 0 := congrFun h (1 : Fin 3)
  have h₂ : hopfCoord0 z.1 = 0 := congrFun h (2 : Fin 3)
  have hu := (hirzOne_unit_coord_nonzero z.1).resolve_left (not_not_intro h₂)
  rcases hirzOne_unit_coord_nonzero z.2 with hv | hv
  · exact (mul_ne_zero hu hv) h₀
  · exact (mul_ne_zero hu hv) h₁

def hirzOneSphereToIncidence (z : HirzSpheres) : HirzOneIncidence :=
  ⟨(Projectivization.mk ℂ (hirzOneTriple z) (hirzOneTriple_ne_zero z),hopfProjectivization 1 z.2),
    by
      apply (hirzOneIncidence_mk_iff _ _ _ _).2
      change (hopfCoord1 z.1 * hopfCoord0 z.2) * hopfCoord1 z.2 =
        (hopfCoord1 z.1 * hopfCoord1 z.2) * hopfCoord0 z.2
      ring⟩

theorem hirzOneSphereToIncidence_continuous : Continuous hirzOneSphereToIncidence := by
  have h₀ : Continuous (fun s : ReebUnitSphere 1 ↦ hopfCoord0 s) :=
    (continuous_apply (0 : Fin 2)).comp ((complexCoordinates_continuous 1).comp continuous_subtype_val)
  have h₁ : Continuous (fun s : ReebUnitSphere 1 ↦ hopfCoord1 s) :=
    (continuous_apply (1 : Fin 2)).comp ((complexCoordinates_continuous 1).comp continuous_subtype_val)
  have h : Continuous hirzOneTriple := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (h₁.comp continuous_fst).mul (h₀.comp continuous_snd)
    · exact (h₁.comp continuous_fst).mul (h₁.comp continuous_snd)
    · exact h₀.comp continuous_fst
  exact (((hopfRaw_isQuotientMap 2).continuous.comp (h.subtype_mk _)).prodMk
    ((hopfProjection_continuous 1).comp continuous_snd)).subtype_mk _

theorem hirzOneTriple_scale (g : HirzTorus) (z : HirzSpheres) :
    hirzOneTriple (hirzNormalizedScale 1 g z) = ((g.1:ℂ)*(g.2:ℂ)) • hirzOneTriple z := by
  change hirzOneTriple (hirzDiagonalSphere (g.1*g.2^1) g.1 z.1,hopfCircleScale 1 g.2 z.2) = _
  rw [pow_one]
  funext i
  fin_cases i
  · change hopfCoord1 (hirzDiagonalSphere (g.1*g.2) g.1 z.1) *
      hopfCoord0 (hopfCircleScale 1 g.2 z.2) =
      ((g.1:ℂ)*(g.2:ℂ))*(hopfCoord1 z.1*hopfCoord0 z.2)
    rw [hirzDiagonalSphere_1,hirzCoord_scale_0]
    ring
  · change hopfCoord1 (hirzDiagonalSphere (g.1*g.2) g.1 z.1) *
      hopfCoord1 (hopfCircleScale 1 g.2 z.2) =
      ((g.1:ℂ)*(g.2:ℂ))*(hopfCoord1 z.1*hopfCoord1 z.2)
    rw [hirzDiagonalSphere_1,hirzCoord_scale_1]
    ring
  · change hopfCoord0 (hirzDiagonalSphere (g.1*g.2) g.1 z.1) =
      ((g.1:ℂ)*(g.2:ℂ))*hopfCoord0 z.1
    rw [hirzDiagonalSphere_0,Circle.coe_mul]

theorem hirzOneSphereToIncidence_scale (g : HirzTorus) (z : HirzSpheres) :
    hirzOneSphereToIncidence (hirzNormalizedScale 1 g z) = hirzOneSphereToIncidence z := by
  apply Subtype.ext
  apply Prod.ext
  · exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_,(hirzOneTriple_scale g z).symm⟩
  · exact hopfCircleScale_projects 1 _ _

end CannasHarness.Delzant.Ch29Hirzebruch
