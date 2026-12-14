import CannasHarness.Chapter11ActualS3PoleCoordinates
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.Linarith

/-! The two actual stereographic charts, built from the standard Euclidean S³,
not assumed from an unavailable manifold or covering object. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3Stereo
open Set
open scoped ContDiff
open Ch11OriginalHopfPositive (Ambient actualSquaredRadius
  actual_radius_squared_is_real_euclidean)

def actualStereoAmbient (s : ℝ) (p : Ambient) : X3 :=
  (1 - s * actualHeight p)⁻¹ • actualHorizontal p

def actualStereoFromAmbient (s : ℝ) (x : X3) : Ambient :=
  actualJoin (s * (actualHorizontalSq x - 1) / (actualHorizontalSq x + 1),
    (2 / (actualHorizontalSq x + 1)) • x)

theorem actual_stereo_from_sq_sphere (s : ℝ) (hs : s^2 = 1) (x : X3) :
    actualSquaredRadius (actualStereoFromAmbient s x) = 1 := by
  unfold actualStereoFromAmbient
  rw [actual_join_radius_sq, actual_horizontal_sq_smul, div_pow, div_pow, mul_pow, hs, one_mul]
  have hn : actualHorizontalSq x + 1 ≠ 0 := by
    have := actual_horizontal_sq_nonneg x
    linarith
  field_simp
  ring

def actualStereoFrom (s : ℝ) (hs : s^2 = 1) (x : X3) : S3 :=
  ⟨actualStereoFromAmbient s x, by
    have h := actual_stereo_from_sq_sphere s hs x
    rw [actual_radius_squared_is_real_euclidean] at h
    have hn : ‖actualStereoFromAmbient s x‖ = 1 := by
      nlinarith [norm_nonneg (actualStereoFromAmbient s x)]
    simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩

@[simp] theorem actual_stereo_from_height (s : ℝ) (hs : s^2 = 1) (x : X3) :
    actualHeight (actualStereoFrom s hs x).1 =
      s * (actualHorizontalSq x - 1) / (actualHorizontalSq x + 1) := rfl

@[simp] theorem actual_stereo_from_horizontal (s : ℝ) (hs : s^2 = 1) (x : X3) :
    actualHorizontal (actualStereoFrom s hs x).1 = (2 / (actualHorizontalSq x + 1)) • x := rfl

theorem actual_stereo_from_same_denominator (s : ℝ) (hs : s^2 = 1) (x : X3) :
    1 - s * actualHeight (actualStereoFrom s hs x).1 = 2 / (actualHorizontalSq x + 1) := by
  have hn : actualHorizontalSq x + 1 ≠ 0 := by
    have := actual_horizontal_sq_nonneg x
    linarith
  rw [actual_stereo_from_height]
  calc
    _ = 1 - s^2 * (actualHorizontalSq x - 1) / (actualHorizontalSq x + 1) := by ring
    _ = _ := by rw [hs]; field_simp; ring

theorem actual_stereo_to_from (s : ℝ) (hs : s^2 = 1) (x : X3) :
    actualStereoAmbient s (actualStereoFrom s hs x).1 = x := by
  have hn : actualHorizontalSq x + 1 ≠ 0 := by
    have := actual_horizontal_sq_nonneg x
    linarith
  have h : 2 / (actualHorizontalSq x + 1) ≠ 0 := div_ne_zero (by norm_num) hn
  simp only [actualStereoAmbient, actual_stereo_from_same_denominator s hs,
    actual_stereo_from_horizontal, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem actual_stereo_from_avoids_pole (s : ℝ) (hs : s^2 = 1) (x : X3) :
    actualStereoFrom s hs x ≠ actualPole s hs := by
  rw [actual_pole_domain_characterization s hs, actual_stereo_from_same_denominator s hs]
  apply div_ne_zero (by norm_num)
  have := actual_horizontal_sq_nonneg x
  linarith

theorem actual_stereo_to_horizontal_sq (s : ℝ) (hs : s^2 = 1) (p : S3)
    (hd : 1 - s * actualHeight p.1 ≠ 0) :
    actualHorizontalSq (actualStereoAmbient s p.1) =
      (1 + s * actualHeight p.1) / (1 - s * actualHeight p.1) := by
  have hp := actual_sphere_height_horizontal p
  have hps : (s * actualHeight p.1)^2 + actualHorizontalSq (actualHorizontal p.1) = 1 := by
    rw [mul_pow, hs, one_mul]
    exact hp
  have hq : actualHorizontalSq (actualHorizontal p.1) =
      (1 - s * actualHeight p.1) * (1 + s * actualHeight p.1) := by nlinarith
  rw [actualStereoAmbient, actual_horizontal_sq_smul, hq]
  field_simp

theorem actual_stereo_from_to (s : ℝ) (hs : s^2 = 1) (p : S3)
    (hd : 1 - s * actualHeight p.1 ≠ 0) :
    actualStereoFrom s hs (actualStereoAmbient s p.1) = p := by
  let h := actualHeight p.1
  let d := 1 - s*h
  let q := actualHorizontalSq (actualStereoAmbient s p.1)
  have hd' : d ≠ 0 := hd
  have hq : q = (1+s*h)/d := actual_stereo_to_horizontal_sq s hs p hd
  have hp : q+1 = 2/d := by
    rw [hq]
    field_simp
    dsimp [d]
    ring
  have hm : q-1 = (2*s*h)/d := by
    rw [hq]
    field_simp
    dsimp [d]
    ring
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hh : s*(q-1)/(q+1) = h := by
    rw [hm,hp]
    calc
      _ = s * (s*h) := by field_simp
      _ = h := by rw [← mul_assoc, ← pow_two, hs, one_mul]
  have hx : (2/(q+1)) • actualStereoAmbient s p.1 = actualHorizontal p.1 := by
    have hcoef : (2 : ℝ)/(q+1) = d := by rw [hp]; field_simp
    rw [hcoef]
    change d • (d⁻¹ • actualHorizontal p.1) = actualHorizontal p.1
    rw [smul_smul, mul_inv_cancel₀ hd', one_smul]
  apply Subtype.ext
  change actualJoin (s*(q-1)/(q+1), (2/(q+1)) • actualStereoAmbient s p.1) = p.1
  rw [hh,hx]
  exact actual_join_split p.1

theorem actual_stereo_ambient_smooth (s : ℝ) :
    ContDiffOn ℝ ∞ (actualStereoAmbient s) {p | 1 - s * actualHeight p ≠ 0} := by
  have hd : ContDiff ℝ ∞ (fun p : Ambient => 1 - s * actualHeight p) :=
    contDiff_const.sub (contDiff_const.mul actualHeight.contDiff)
  unfold actualStereoAmbient
  exact (hd.contDiffOn.inv fun _ hp => hp).smul actualHorizontal.contDiff.contDiffOn

theorem actual_stereo_from_ambient_smooth (s : ℝ) :
    ContDiff ℝ ∞ (actualStereoFromAmbient s) := by
  have hd : ContDiff ℝ ∞ (fun x : X3 => (actualHorizontalSq x + 1)⁻¹) :=
    (actual_horizontal_sq_smooth.add contDiff_const).inv (fun x => by
      have := actual_horizontal_sq_nonneg x
      linarith)
  have hh : ContDiff ℝ ∞ (fun x : X3 => s * (actualHorizontalSq x - 1) /
      (actualHorizontalSq x + 1)) := by
    simpa only [div_eq_mul_inv] using
      (contDiff_const.mul (actual_horizontal_sq_smooth.sub contDiff_const)).mul hd
  have hs : ContDiff ℝ ∞ (fun x : X3 => 2 / (actualHorizontalSq x + 1)) := by
    simpa only [div_eq_mul_inv] using (contDiff_const (c := (2 : ℝ))).mul hd
  have hx : ContDiff ℝ ∞ (fun x : X3 => (2 / (actualHorizontalSq x + 1)) • x) :=
    hs.smul (contDiff_id : ContDiff ℝ ∞ (fun x : X3 => x))
  exact actualJoin.contDiff.comp (hh.prodMk hx)

def actualStereo (s : ℝ) (hs : s^2 = 1) : OpenPartialHomeomorph S3 X3 where
  toFun p := actualStereoAmbient s p.1
  invFun := actualStereoFrom s hs
  source := {actualPole s hs}ᶜ
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun x _ => actual_stereo_from_avoids_pole s hs x
  left_inv' := fun p hp => actual_stereo_from_to s hs p ((actual_pole_domain_characterization s hs p).1 hp)
  right_inv' := fun x _ => actual_stereo_to_from s hs x
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun :=
    (actual_stereo_ambient_smooth s).continuousOn.comp continuous_subtype_val.continuousOn
      (fun p hp => (actual_pole_domain_characterization s hs p).1 hp)
  continuousOn_invFun :=
    ((actual_stereo_from_ambient_smooth s).continuous.subtype_mk
      (fun x => (actualStereoFrom s hs x).2)).continuousOn

theorem actual_stereo_source (s : ℝ) (hs : s^2 = 1) :
    (actualStereo s hs).source = {actualPole s hs}ᶜ := rfl

theorem actual_stereo_target (s : ℝ) (hs : s^2 = 1) :
    (actualStereo s hs).target = Set.univ := rfl

#print axioms actual_stereo_from_sq_sphere
#print axioms actual_stereo_to_from
#print axioms actual_stereo_from_to
#print axioms actual_stereo_ambient_smooth
#print axioms actual_stereo_from_ambient_smooth
#print axioms actualStereo
end CannasHarness.Smooth.Ch11ActualS3Stereo

