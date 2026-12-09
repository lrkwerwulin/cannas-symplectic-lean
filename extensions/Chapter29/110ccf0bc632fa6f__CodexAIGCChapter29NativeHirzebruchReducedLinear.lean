import CannasHarness.CodexAIGCChapter29NativeHirzebruchReductionKernel
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Pointwise linear reduction on the literal quotient of the
actual moment kernel by the actual infinitesimal orbit plane.
This is not yet a smoothly varying quotient tangent bundle. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace CannasHarness.Delzant.Ch29Hirzebruch

theorem hirzPairing_swap (u v : HirzAmbient) :
    hirzStandardPairing u v = -hirzStandardPairing v u := by
  simp only [hirzStandardPairing,hirzComplexPairing]
  ring

theorem hirzPairing_self (u : HirzAmbient) : hirzStandardPairing u u = 0 := by
  simp only [hirzStandardPairing,hirzComplexPairing]
  ring

abbrev HirzMomentTangent (n : ℕ) (p : HirzAmbient) := ↥(hirzMomentKernel n p)

/-- Actual restricted bilinear map, not a prescribed pairing on
an unrelated linear quotient. -/
def hirzTangentPairing (n : ℕ) (p : HirzAmbient) :
    HirzMomentTangent n p →ₗ[ℝ] HirzMomentTangent n p →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ hirzStandardPairing u.val v.val
      map_add' := fun x y ↦ hirzPairing_add_right u.val x.val y.val
      map_smul' := fun a x ↦ hirzPairing_smul_right a u.val x.val }
  map_add' x y := by
    apply LinearMap.ext
    intro w
    change hirzStandardPairing (x.val+y.val) w.val =
      hirzStandardPairing x.val w.val + hirzStandardPairing y.val w.val
    rw [hirzPairing_swap (x.val+y.val),hirzPairing_add_right,
      hirzPairing_swap x.val w.val,hirzPairing_swap y.val w.val]
    ring
  map_smul' a x := by
    apply LinearMap.ext
    intro w
    change hirzStandardPairing (a • x.val) w.val = a*hirzStandardPairing x.val w.val
    rw [hirzPairing_swap (a • x.val),hirzPairing_smul_right,
      hirzPairing_swap x.val w.val]
    ring

theorem hirzTangentPairing_apply (n : ℕ) (p : HirzAmbient)
    (u v : HirzMomentTangent n p) :
    hirzTangentPairing n p u v = hirzStandardPairing u.val v.val := rfl

/-- This radical is exactly the actual infinitesimal orbit subspace
at each point of the literal regular level. -/
abbrev hirzTangentRadical (n : ℕ) (p : HirzAmbient) :
    Submodule ℝ (HirzMomentTangent n p) :=
  LinearMap.ker (hirzTangentPairing n p)

theorem hirzTangentRadical_iff (n : ℕ) (p : HirzLevel n)
    (u : HirzMomentTangent n p.val) :
    u ∈ hirzTangentRadical n p.val ↔ ∃ a b : ℝ, u.val = hirzInfinitesimal n a b p.val := by
  rw [← hirzPairing_kernel_radical_iff]
  constructor
  · intro hu
    refine ⟨u.property,fun w hw ↦ ?_⟩
    change hirzTangentPairing n p.val u = 0 at hu
    exact congrArg (fun f : HirzMomentTangent n p.val →ₗ[ℝ] ℝ ↦ f ⟨w,hw⟩) hu
  · rintro ⟨_,hu⟩
    change hirzTangentPairing n p.val u = 0
    apply LinearMap.ext
    intro w
    exact hu w.val w.property

abbrev HirzReducedLinear (n : ℕ) (p : HirzAmbient) :=
  HirzMomentTangent n p ⧸ hirzTangentRadical n p

private def hirzRightLift (n : ℕ) (p : HirzAmbient) (u : HirzMomentTangent n p) :
    HirzReducedLinear n p →ₗ[ℝ] ℝ :=
  (hirzTangentRadical n p).liftQ (hirzTangentPairing n p u) (by
    intro v hv
    change hirzTangentPairing n p v = 0 at hv
    change hirzStandardPairing u.val v.val = 0
    rw [hirzPairing_swap u.val v.val]
    have he := congrArg (fun f : HirzMomentTangent n p →ₗ[ℝ] ℝ ↦ f u) hv
    change hirzStandardPairing v.val u.val = 0 at he
    rw [he,neg_zero])

private def hirzRightLiftLinear (n : ℕ) (p : HirzAmbient) :
    HirzMomentTangent n p →ₗ[ℝ] HirzReducedLinear n p →ₗ[ℝ] ℝ where
  toFun := hirzRightLift n p
  map_add' u v := by
    apply LinearMap.ext
    intro t
    obtain ⟨w,rfl⟩ := (hirzTangentRadical n p).mkQ_surjective t
    exact congrArg (fun f : HirzMomentTangent n p →ₗ[ℝ] ℝ ↦ f w)
      (map_add (hirzTangentPairing n p) u v)
  map_smul' r u := by
    apply LinearMap.ext
    intro t
    obtain ⟨w,rfl⟩ := (hirzTangentRadical n p).mkQ_surjective t
    exact congrArg (fun f : HirzMomentTangent n p →ₗ[ℝ] ℝ ↦ f w)
      (map_smul (hirzTangentPairing n p) r u)

/-- The actual reduced alternating pairing on the linear quotient.
There is one such linear quotient at each original level point. -/
def hirzReducedLinearPairing (n : ℕ) (p : HirzAmbient) :
    HirzReducedLinear n p →ₗ[ℝ] HirzReducedLinear n p →ₗ[ℝ] ℝ :=
  (hirzTangentRadical n p).liftQ (hirzRightLiftLinear n p) (by
    intro u hu
    change hirzTangentPairing n p u = 0 at hu
    change hirzRightLiftLinear n p u = 0
    apply LinearMap.ext
    intro t
    obtain ⟨v,rfl⟩ := (hirzTangentRadical n p).mkQ_surjective t
    exact congrArg (fun f : HirzMomentTangent n p →ₗ[ℝ] ℝ ↦ f v) hu)

theorem hirzReducedLinearPairing_mk (n : ℕ) (p : HirzAmbient) (u v : HirzMomentTangent n p) :
    hirzReducedLinearPairing n p ((hirzTangentRadical n p).mkQ u)
      ((hirzTangentRadical n p).mkQ v) = hirzStandardPairing u.val v.val := rfl

theorem hirzReducedLinearPairing_alternating (n : ℕ) (p : HirzAmbient)
    (u : HirzReducedLinear n p) : hirzReducedLinearPairing n p u u = 0 := by
  obtain ⟨v,rfl⟩ := (hirzTangentRadical n p).mkQ_surjective u
  exact hirzPairing_self v.val

theorem hirzReducedLinearPairing_nondegenerate (n : ℕ) (p : HirzAmbient)
    (u : HirzReducedLinear n p) (h : ∀ v, hirzReducedLinearPairing n p u v = 0) : u = 0 := by
  obtain ⟨v,rfl⟩ := (hirzTangentRadical n p).mkQ_surjective u
  have hv : v ∈ hirzTangentRadical n p := by
    change hirzTangentPairing n p v = 0
    apply LinearMap.ext
    intro w
    exact h ((hirzTangentRadical n p).mkQ w)
  have hker : v ∈ LinearMap.ker (hirzTangentRadical n p).mkQ := by
    rw [Submodule.ker_mkQ]
    exact hv
  exact hker

end CannasHarness.Delzant.Ch29Hirzebruch
