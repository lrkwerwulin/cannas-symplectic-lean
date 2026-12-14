import CannasHarness.Chapter11OriginalHopfS3RadialTangents
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-! The actual standard S³ from Cannas, and its pole/three-coordinate splitting.
This is a geometric dependency for the H²(S³) sentence (physical p.73 b011). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3Stereo
open scoped BigOperators ContDiff
open Ch11OriginalHopfPositive (Ambient ActualUnitSphere actualSquaredRadius
  actual_radius_squared_is_real_euclidean actual_unit_sphere_norm)

abbrev X3 := Fin 3 → ℝ
abbrev S3 := ActualUnitSphere

def actualHeight : Ambient →L[ℝ] ℝ := EuclideanSpace.proj 0

def actualHorizontal : Ambient →L[ℝ] X3 :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.succ

def actualJoin : ℝ × X3 →L[ℝ] Ambient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℝ ℝ X3)
      (fun i => (ContinuousLinearMap.proj i : X3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ X3))))

def actualHorizontalSq (x : X3) : ℝ := ∑ i, (x i)^2

@[simp] theorem actual_height_apply (p : Ambient) : actualHeight p = p 0 := rfl

@[simp] theorem actual_horizontal_apply (p : Ambient) (i : Fin 3) :
    actualHorizontal p i = p i.succ := rfl

@[simp] theorem actual_join_zero (h : ℝ) (x : X3) : actualJoin (h,x) 0 = h := rfl

@[simp] theorem actual_join_succ (h : ℝ) (x : X3) (i : Fin 3) :
    actualJoin (h,x) i.succ = x i := rfl

@[simp] theorem actual_join_height (h : ℝ) (x : X3) : actualHeight (actualJoin (h,x)) = h := rfl

@[simp] theorem actual_join_horizontal (h : ℝ) (x : X3) :
    actualHorizontal (actualJoin (h,x)) = x := rfl

theorem actual_join_split (p : Ambient) : actualJoin (actualHeight p, actualHorizontal p) = p := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem actual_radius_is_height_sq_add_horizontal_sq (p : Ambient) :
    actualSquaredRadius p = (actualHeight p)^2 + actualHorizontalSq (actualHorizontal p) := by
  symm
  exact (Fin.sum_univ_succ (fun i : Fin 4 => (p i)^2)).symm

theorem actual_join_radius_sq (h : ℝ) (x : X3) :
    actualSquaredRadius (actualJoin (h,x)) = h^2 + actualHorizontalSq x := by
  rw [actual_radius_is_height_sq_add_horizontal_sq, actual_join_height, actual_join_horizontal]

theorem actual_sphere_height_horizontal (p : S3) :
    (actualHeight p.1)^2 + actualHorizontalSq (actualHorizontal p.1) = 1 := by
  rw [← actual_radius_is_height_sq_add_horizontal_sq, actual_radius_squared_is_real_euclidean,
    actual_unit_sphere_norm, one_pow]

theorem actual_horizontal_sq_nonneg (x : X3) : 0 ≤ actualHorizontalSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem actual_horizontal_sq_eq_zero_iff (x : X3) : actualHorizontalSq x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    funext i
    have hi : (x i)^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1 hx
        i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [actualHorizontalSq]

theorem actual_horizontal_sq_pos {x : X3} (hx : x ≠ 0) : 0 < actualHorizontalSq x :=
  lt_of_le_of_ne (actual_horizontal_sq_nonneg x)
    (Ne.symm ((actual_horizontal_sq_eq_zero_iff x).not.mpr hx))

theorem actual_horizontal_sq_smul (a : ℝ) (x : X3) :
    actualHorizontalSq (a • x) = a^2 * actualHorizontalSq x := by
  simp only [actualHorizontalSq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]

theorem actual_horizontal_sq_smooth : ContDiff ℝ ∞ actualHorizontalSq := by
  unfold actualHorizontalSq
  refine ContDiff.sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => ?_)
  exact (ContinuousLinearMap.proj i : X3 →L[ℝ] ℝ).contDiff.pow 2

def actualPole (s : ℝ) (hs : s^2 = 1) : S3 :=
  ⟨actualJoin (s,0), by
    have h : ‖actualJoin (s,(0 : X3))‖ ^ 2 = 1 := by
      rw [← actual_radius_squared_is_real_euclidean, actual_join_radius_sq, hs]
      simp [actualHorizontalSq]
    have hn : ‖actualJoin (s,(0 : X3))‖ = 1 := by nlinarith [norm_nonneg (actualJoin (s,(0:X3)))]
    simpa [Metric.mem_sphere, dist_zero_right] using hn⟩

theorem actual_sphere_height_eq_pole_iff (s : ℝ) (hs : s^2 = 1) (p : S3) :
    actualHeight p.1 = s ↔ p = actualPole s hs := by
  constructor
  · intro hp
    have hq := actual_sphere_height_horizontal p
    rw [hp, hs] at hq
    have hx : actualHorizontal p.1 = 0 := (actual_horizontal_sq_eq_zero_iff _).1 (by linarith)
    apply Subtype.ext
    change p.1 = actualJoin (s,0)
    rw [← actual_join_split p.1, hp, hx]
  · rintro rfl
    rfl

theorem actual_pole_domain_characterization (s : ℝ) (hs : s^2 = 1) (p : S3) :
    p ≠ actualPole s hs ↔ 1 - s * actualHeight p.1 ≠ 0 := by
  constructor
  · intro hh h
    apply hh
    apply (actual_sphere_height_eq_pole_iff s hs p).1
    have hp : s * actualHeight p.1 = 1 := by linarith
    calc
      actualHeight p.1 = s * (s * actualHeight p.1) := by
        rw [← mul_assoc, ← pow_two, hs, one_mul]
      _ = s := by rw [hp, mul_one]
  · intro hn hh
    apply hn
    rw [(actual_sphere_height_eq_pole_iff s hs p).2 hh, ← pow_two, hs, sub_self]

theorem actual_opposite_poles_distinct (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) :
    actualPole s hs ≠ actualPole (-s) ht := by
  intro h
  have hh := congrArg (fun p : S3 => actualHeight p.1) h
  change s = -s at hh
  have hz : s = 0 := by linarith
  rw [hz] at hs
  norm_num at hs

#print axioms actual_radius_is_height_sq_add_horizontal_sq
#print axioms actual_horizontal_sq_smooth
#print axioms actual_sphere_height_eq_pole_iff
#print axioms actual_pole_domain_characterization
end CannasHarness.Smooth.Ch11ActualS3Stereo

