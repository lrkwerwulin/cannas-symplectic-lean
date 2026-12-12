import CannasHarness.Chapter11StandardSphereComplete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! # The actual global phase-rotation flow on the native odd sphere
The factor2 is fixed by the printed contact potential's coefficient1/2.
All sphere membership, smoothness, group and derivative identities are proved.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11SpherePhaseRotation
open Ch11SphereCoordinateComplex
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin (2*n+1))
local instance dimFact (n : ℕ) : Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) :=
  ⟨by simp [ReebSphereAmbient]⟩

/-- The literal ambient rotation at angular speed2. -/
def rotateVector (n : ℕ) (t : ℝ) (p : ReebSphereAmbient n) : ReebSphereAmbient n :=
  Real.cos (2*t) • p + Real.sin (2*t) • complexOperator n p

theorem complexOperator_orthogonal (n : ℕ) (u v : ReebSphereAmbient n) :
    inner ℝ (complexOperator n u) (complexOperator n v) = inner ℝ u v := by
  rw [complexOperator_skew n,complexOperator_square,inner_neg_right,neg_neg]

theorem complexOperator_diagonal (n : ℕ) (u : ReebSphereAmbient n) : inner ℝ u (complexOperator n u) = 0 := by
  have h := complexOperator_skew n u u
  have hc : inner ℝ (complexOperator n u) u = inner ℝ u (complexOperator n u) := real_inner_comm _ _
  rw [hc] at h
  linarith

theorem rotateVector_inner_self (n : ℕ) (t : ℝ) (p : ReebSphereAmbient n) :
    inner ℝ (rotateVector n t p) (rotateVector n t p) = inner ℝ p p := by
  have hdiag := complexOperator_diagonal n p
  have hdiag' : inner ℝ (complexOperator n p) p = 0 := (real_inner_comm _ _).trans hdiag
  simp only [rotateVector,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hdiag,hdiag',complexOperator_orthogonal,mul_zero,zero_add,add_zero]
  nlinarith only [congrArg (fun r : ℝ => r * inner ℝ p p) (Real.sin_sq_add_cos_sq (2*t))]

theorem rotateVector_mem (n : ℕ) (t : ℝ) (p : ReebUnitSphere n) :
    rotateVector n t p.val ∈ sphere (0 : ReebSphereAmbient n) 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  have h := rotateVector_inner_self n t p.val
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp p.property] at h
  nlinarith [norm_nonneg (rotateVector n t p.val)]

def phase (n : ℕ) (t : ℝ) (p : ReebUnitSphere n) : ReebUnitSphere n :=
  ⟨rotateVector n t p.val,rotateVector_mem n t p⟩

theorem phase_zero (n : ℕ) (p : ReebUnitSphere n) : phase n 0 p = p := by
  apply Subtype.ext
  simp [phase,rotateVector]

theorem phase_add (n : ℕ) (s t : ℝ) (p : ReebUnitSphere n) :
    phase n s (phase n t p) = phase n (s+t) p := by
  apply Subtype.ext
  change rotateVector n s (rotateVector n t p.val) = rotateVector n (s+t) p.val
  simp only [rotateVector,map_add,map_smul,complexOperator_square]
  rw [show (2:ℝ)*(s+t)=2*s+2*t by ring,Real.cos_add,Real.sin_add]
  module

/-- Smoothness in the native stereographic sphere, not only the ambient space. -/
theorem phase_smooth (n : ℕ) :
    ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Model n) ∞
      (fun pt : ReebUnitSphere n × ℝ => phase n pt.2 pt.1) := by
  have hp : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun pt : ReebUnitSphere n × ℝ => pt.1.val) := contMDiff_coe_sphere.comp contMDiff_fst
  have ht : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun pt : ReebUnitSphere n × ℝ => (2:ℝ)*pt.2) := ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contDiff.contMDiff.comp contMDiff_snd
  have hc : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun pt : ReebUnitSphere n × ℝ => Real.cos (2*pt.2)) := Real.contDiff_cos.contMDiff.comp ht
  have hs : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun pt : ReebUnitSphere n × ℝ => Real.sin (2*pt.2)) := Real.contDiff_sin.contMDiff.comp ht
  have hj : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun pt : ReebUnitSphere n × ℝ => complexOperator n pt.1.val) :=
    (complexOperator n).contDiff.contMDiff.comp hp
  have hAmbient : ContMDiff ((𝓘(ℝ,Model n)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ReebSphereAmbient n) ∞
      (fun pt : ReebUnitSphere n × ℝ => rotateVector n pt.2 pt.1.val) :=
    (hc.smul hp).add (hs.smul hj)
  exact hAmbient.codRestrict_sphere (fun pt => rotateVector_mem n pt.2 pt.1)

theorem orbit_smooth (n : ℕ) (p : ReebUnitSphere n) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) ∞ (fun t : ℝ => phase n t p) := by
  have ht : ContDiff ℝ ∞ (fun t : ℝ => (2:ℝ)*t) :=
    ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contDiff
  have hc : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (2*t)) := Real.contDiff_cos.comp ht
  have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (2*t)) := Real.contDiff_sin.comp ht
  have hAmbient : ContDiff ℝ ∞ (fun t : ℝ => rotateVector n t p.val) :=
    (hc.smul contDiff_const).add (hs.smul contDiff_const)
  exact hAmbient.contMDiff.codRestrict_sphere (n := 2*n+1) (fun t => rotateVector_mem n t p)

/-- The exact ambient derivative at every time, at the printed speed2. -/
theorem ambient_hasDerivAt (n : ℕ) (p : ReebUnitSphere n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (phase n s p).val) ((2 : ℝ) • complexOperator n (phase n t p).val) t := by
  have hc := (Real.hasDerivAt_cos (2*t)).comp t ((hasDerivAt_id t).const_mul 2)
  have hs := (Real.hasDerivAt_sin (2*t)).comp t ((hasDerivAt_id t).const_mul 2)
  convert! (hc.smul_const p.val).add (hs.smul_const (complexOperator n p.val)) using 1
  change (2 : ℝ) • complexOperator n (rotateVector n t p.val) = _
  simp only [rotateVector,map_add,map_smul,complexOperator_square]
  module

/-- The actual flow is pi-periodic, as forced by angular speed2. -/
theorem phase_periodic (n : ℕ) (p : ReebUnitSphere n) : Function.Periodic (fun t => phase n t p) Real.pi := by
  intro t
  apply Subtype.ext
  change rotateVector n (t+Real.pi) p.val = rotateVector n t p.val
  simp only [rotateVector,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]
end CannasHarness.Smooth.Ch11SpherePhaseRotation
