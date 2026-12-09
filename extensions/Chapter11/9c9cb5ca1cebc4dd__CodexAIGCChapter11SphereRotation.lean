import CannasHarness.CodexAIGCChapter11SphereReebTangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold InnerProductSpace
open Metric

namespace CannasHarness.Smooth.Ch11Sphere

variable (n : ℕ)
local notation "A₀" => ReebSphereAmbient n
local notation "S₀" => ReebUnitSphere n
local notation "M₀" => SphereModel n
local notation "I₀" => 𝓡 (2 * n + 1)
local notation "I₁" => 𝓘(ℝ,ReebSphereAmbient n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

local instance dimSphereAmbientFlow : Fact (Module.finrank ℝ A₀ = (2 * n + 1) + 1) :=
  ⟨by simp⟩

private theorem norm_sq_linearCombination (p : A₀) (a b : ℝ) :
    ‖a • p + b • quarterTurn n p‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖p‖ ^ 2 := by
  have hp := inner_quarterTurn_self n p
  have hq : ⟪p,quarterTurn n p⟫_ℝ = 0 := by rw [real_inner_comm, hp]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hq, hp, inner_quarterTurn_quarterTurn]
  ring

/-- The ambient map (e^{2it}p=cos(2t)p+sin(2t)Jp). -/
def ambientRotate (t : ℝ) (p : A₀) : A₀ :=
    Real.cos (2*t) • p + Real.sin (2*t) • quarterTurn n p

theorem ambientRotate_mem (t : ℝ) (p : S₀) :
    ambientRotate n t p.val ∈ Metric.sphere (0 : A₀) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := norm_sq_linearCombination n p.val (Real.cos (2*t)) (Real.sin (2*t))
  rw [Real.cos_sq_add_sin_sq, mem_sphere_zero_iff_norm.mp p.property] at h
  have h2 : ‖ambientRotate n t p.val‖ ^ 2 = 1 := by
    simpa [ambientRotate] using h
  nlinarith only [h2, norm_nonneg (ambientRotate n t p.val)]

/-- Rotation on the actual unit sphere, defined for all real times. -/
def rotate (t : ℝ) (p : S₀) : S₀ := ⟨ambientRotate n t p.val, ambientRotate_mem n t p⟩

theorem rotate_zero (p : S₀) : rotate n 0 p = p := by
  apply Subtype.ext
  change ambientRotate n 0 p.val = p.val
  simp [ambientRotate]

/-- Together with `rotate_zero`, this is the all-time flow law. -/
theorem rotate_add (t s : ℝ) (p : S₀) :
    rotate n (t + s) p = rotate n t (rotate n s p) := by
  apply Subtype.ext
  change ambientRotate n (t+s) p.val = ambientRotate n t (ambientRotate n s p.val)
  simp only [ambientRotate, mul_add, Real.cos_add, Real.sin_add, map_add, map_smul, quarterTurn_sq]
  module

theorem rotate_contMDiff :
    ContMDiff ((Iᵣ).prod I₀) I₀ ∞ (fun z : ℝ × S₀ ↦ rotate n z.1 z.2) := by
  let f : ℝ × S₀ → A₀ := fun z ↦ ambientRotate n z.1 z.2.val
  have htime : ContMDiff ((Iᵣ).prod I₀) Iᵣ ∞ (fun z : ℝ × S₀ ↦ 2 * z.1) :=
    (show ContDiff ℝ ∞ (fun s : ℝ ↦ 2*s) from contDiff_const.mul contDiff_id).contMDiff.comp
      contMDiff_fst
  have hval : ContMDiff ((Iᵣ).prod I₀) I₁ ∞ (fun z : ℝ × S₀ ↦ z.2.val) :=
    (contMDiff_coe_sphere (n := 2*n+1)).comp contMDiff_snd
  have hJ : ContMDiff ((Iᵣ).prod I₀) I₁ ∞ (fun z : ℝ × S₀ ↦ quarterTurn n z.2.val) :=
    (quarterTurn n).contDiff.contMDiff.comp hval
  have hcos : ContMDiff ((Iᵣ).prod I₀) Iᵣ ∞ (fun z : ℝ × S₀ ↦ Real.cos (2 * z.1)) :=
    Real.contDiff_cos.contMDiff.comp htime
  have hsin : ContMDiff ((Iᵣ).prod I₀) Iᵣ ∞ (fun z : ℝ × S₀ ↦ Real.sin (2 * z.1)) :=
    Real.contDiff_sin.contMDiff.comp htime
  have h : ContMDiff ((Iᵣ).prod I₀) I₁ ∞ f := (hcos.smul hval).add (hsin.smul hJ)
  exact h.codRestrict_sphere (fun z ↦ ambientRotate_mem n z.1 z.2)

theorem ambientRotate_hasDerivAt (t : ℝ) (p : A₀) :
    HasDerivAt (fun s ↦ ambientRotate n s p) ((2 : ℝ) • quarterTurn n (ambientRotate n t p)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hc := (Real.hasDerivAt_cos (2*t)).comp t hlin
  have hs := (Real.hasDerivAt_sin (2*t)).comp t hlin
  have h := (hc.smul_const p).add (hs.smul_const (quarterTurn n p))
  have hcalc : (-Real.sin (2*t) * 2) • p +
      (Real.cos (2*t) * 2) • quarterTurn n p =
        (2 : ℝ) • quarterTurn n (ambientRotate n t p) := by
    simp only [ambientRotate, map_add, map_smul, quarterTurn_sq]
    module
  rw [← hcalc]
  exact h

/-- The intersection of the complex line through (p) with the unit sphere,
using the underlying real description of complex scalar multiplication. -/
def hopfFiber (p : S₀) : Set S₀ :=
  {q | ∃ a b : ℝ, q.val = a • p.val + b • quarterTurn n p.val}

/-- The orbits of the explicit all-time integral curves are precisely Hopf
circles. This is a statement about actual line fibres, not a smooth quotient. -/
theorem range_rotate_eq_hopfFiber (p : S₀) :
    Set.range (fun t ↦ rotate n t p) = hopfFiber n p := by
  ext q
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨Real.cos (2*t), Real.sin (2*t), rfl⟩
  · rintro ⟨a,b,hq⟩
    have hNorm := norm_sq_linearCombination n p.val a b
    rw [← hq, mem_sphere_zero_iff_norm.mp q.property,
      mem_sphere_zero_iff_norm.mp p.property] at hNorm
    have hsum : a ^ 2 + b ^ 2 = 1 := by linarith
    let z : ℂ := ⟨a,b⟩
    have hz : ‖z‖ = 1 := by
      have hh : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simpa only [z, pow_two] using hsum
      nlinarith only [hh, norm_nonneg z]
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      norm_num at hz
    have ha : Real.cos z.arg = a := by rw [Complex.cos_arg hz0, hz, div_one]
    have hb : Real.sin z.arg = b := by rw [Complex.sin_arg, hz, div_one]
    refine ⟨z.arg / 2, Subtype.ext ?_⟩
    change ambientRotate n (z.arg / 2) p.val = q.val
    unfold ambientRotate
    rw [show 2 * (z.arg / 2) = z.arg by ring, ha, hb, hq]

end CannasHarness.Smooth.Ch11Sphere
