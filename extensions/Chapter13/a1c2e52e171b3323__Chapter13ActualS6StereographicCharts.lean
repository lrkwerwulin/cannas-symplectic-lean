import CannasHarness.Chapter13ActualS6StereoSplit
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Genuine opposite stereographic maps on the original round S⁶

The model for both charts is the same fixed ambient tangent kernel. The inverse is
identified with the already constructed actual sphere-valued rational curve at time 1.
Explicit denominators, algebraic inverse laws, and ambient smoothness are checked.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Chapter13ActualSixSphere

def actualS6StereoDen (s : ℝ) (x : E7) : ℝ := 1 + s * actualS6Height x

def actualS6StereoRadius (v : ActualS6Model) : ℝ := actualS6ChartQ v / 4

def actualS6StereoBackDen (v : ActualS6Model) : ℝ := 1 + actualS6StereoRadius v

def actualS6StereoC (v : ActualS6Model) : ℝ :=
  (1 - actualS6StereoRadius v) / actualS6StereoBackDen v

def actualS6StereoK (v : ActualS6Model) : ℝ := 1 / actualS6StereoBackDen v

theorem actual_s6_stereo_back_den_pos (v : ActualS6Model) :
    0 < actualS6StereoBackDen v := by
  unfold actualS6StereoBackDen actualS6StereoRadius
  linarith [actual_s6_chart_q_nonneg v]

theorem actual_s6_stereo_den_smooth (s : ℝ) : ContDiff ℝ ∞ (actualS6StereoDen s) :=
  contDiff_const.add (contDiff_const.mul actualS6Height.contDiff)

def actualS6StereoForwardAmbient (s : ℝ) (x : E7) : ActualS6Model :=
  (2 / actualS6StereoDen s x) • actualS6Horiz x

def actualS6StereoBackAmbient (s : ℝ) (v : ActualS6Model) : E7 :=
  actualS6StereoC v • (s • actualS6NorthAmbient) + actualS6StereoK v • (v : E7)

theorem actual_s6_stereo_back_matches_curve (s : ℝ) (hs : s^2=1) (v : ActualS6Model) :
    actualS6StereoBackAmbient s v = actualS6CayleyCurve (actualS6SignedPole s hs) (v : E7) 1 := by
  change actualS6StereoBackAmbient s v =
    ((1 - (⟪(v : E7),(v : E7)⟫/4) * (1:ℝ)^2) /
      (1 + (⟪(v : E7),(v : E7)⟫/4) * (1:ℝ)^2)) • (s • actualS6NorthAmbient) +
    ((1:ℝ) / (1 + (⟪(v : E7),(v : E7)⟫/4) * (1:ℝ)^2)) • (v : E7)
  simp only [actualS6StereoBackAmbient, actualS6StereoC, actualS6StereoK,
    actualS6StereoBackDen, actualS6StereoRadius, actualS6ChartQ, one_pow, mul_one]

theorem actual_s6_stereo_back_mem (s : ℝ) (hs : s^2=1) (v : ActualS6Model) :
    actualS6StereoBackAmbient s v ∈ Metric.sphere (0 : E7) 1 := by
  rw [actual_s6_stereo_back_matches_curve s hs]
  exact actual_six_sphere_cayley_curve_mem (actualS6SignedPole s hs) (v : E7)
    (actual_s6_any_model_tangent_at_pole s hs v) 1

def actualS6StereoBack (s : ℝ) (hs : s^2=1) (v : ActualS6Model) : ActualS6 :=
  ⟨actualS6StereoBackAmbient s v, actual_s6_stereo_back_mem s hs v⟩

theorem actual_s6_stereo_back_height (s : ℝ) (v : ActualS6Model) :
    actualS6Height (actualS6StereoBackAmbient s v) = actualS6StereoC v * s := by
  unfold actualS6StereoBackAmbient
  rw [smul_smul]
  exact actual_s6_height_join (actualS6StereoC v * s) (actualS6StereoK v • v)

theorem actual_s6_stereo_back_horiz (s : ℝ) (v : ActualS6Model) :
    actualS6Horiz (actualS6StereoBackAmbient s v) = actualS6StereoK v • v := by
  unfold actualS6StereoBackAmbient
  rw [smul_smul]
  exact actual_s6_horiz_join (actualS6StereoC v * s) (actualS6StereoK v • v)

theorem actual_s6_stereo_same_den_on_back (s : ℝ) (hs : s^2=1) (v : ActualS6Model) :
    actualS6StereoDen s (actualS6StereoBackAmbient s v) = 2 / actualS6StereoBackDen v := by
  have hd := (actual_s6_stereo_back_den_pos v).ne'
  unfold actualS6StereoDen
  rw [actual_s6_stereo_back_height]
  calc
    _ = 1 + s^2 * actualS6StereoC v := by ring
    _ = _ := by
      rw [hs, one_mul]
      unfold actualS6StereoC
      field_simp [hd]
      unfold actualS6StereoBackDen
      ring

theorem actual_s6_stereo_opposite_den_on_back (s : ℝ) (hs : s^2=1) (v : ActualS6Model) :
    actualS6StereoDen (-s) (actualS6StereoBackAmbient s v) =
      (2 * actualS6StereoRadius v) / actualS6StereoBackDen v := by
  have hd := (actual_s6_stereo_back_den_pos v).ne'
  unfold actualS6StereoDen
  rw [actual_s6_stereo_back_height]
  calc
    _ = 1 - s^2 * actualS6StereoC v := by ring
    _ = _ := by
      rw [hs, one_mul]
      unfold actualS6StereoC
      field_simp [hd]
      unfold actualS6StereoBackDen
      ring

theorem actual_s6_stereo_forward_back (s : ℝ) (hs : s^2=1) (v : ActualS6Model) :
    actualS6StereoForwardAmbient s (actualS6StereoBackAmbient s v) = v := by
  unfold actualS6StereoForwardAmbient
  rw [actual_s6_stereo_same_den_on_back s hs, actual_s6_stereo_back_horiz, smul_smul]
  have hd := (actual_s6_stereo_back_den_pos v).ne'
  have h : (2 : ℝ)/(2/actualS6StereoBackDen v) * actualS6StereoK v = 1 := by
    unfold actualS6StereoK
    field_simp [hd]
  rw [h, one_smul]

theorem actual_s6_stereo_radius_on_forward (s : ℝ) (hs : s^2=1) (x : ActualS6)
    (hd : actualS6StereoDen s (x : E7) ≠ 0) :
    actualS6StereoRadius (actualS6StereoForwardAmbient s (x : E7)) =
      (1 - s * actualS6Height (x : E7)) / actualS6StereoDen s (x : E7) := by
  let a := actualS6Height (x : E7)
  let d := actualS6StereoDen s (x : E7)
  have hd' : d ≠ 0 := hd
  have hsquare : (s*a)^2 = a^2 := by rw [mul_pow, hs, one_mul]
  have hh : actualS6ChartQ (actualS6Horiz (x : E7)) = d * (1 - s*a) := by
    calc
      _ = 1 - a^2 := by linarith [actual_s6_sphere_horizontal_identity x]
      _ = 1 - (s*a)^2 := by rw [hsquare]
      _ = _ := by dsimp [d, actualS6StereoDen, a]; ring
  unfold actualS6StereoRadius actualS6StereoForwardAmbient
  rw [actual_s6_chart_q_smul, hh]
  change ((2/d)^2 * (d * (1-s*a))) / 4 = (1-s*a)/d
  field_simp [hd']
  ring

theorem actual_s6_stereo_back_forward (s : ℝ) (hs : s^2=1) (x : ActualS6)
    (hd : actualS6StereoDen s (x : E7) ≠ 0) :
    actualS6StereoBackAmbient s (actualS6StereoForwardAmbient s (x : E7)) = (x : E7) := by
  let a := s * actualS6Height (x : E7)
  let d := actualS6StereoDen s (x : E7)
  let v := actualS6StereoForwardAmbient s (x : E7)
  have hd' : d ≠ 0 := hd
  have hv : actualS6StereoRadius v = (1-a)/d := actual_s6_stereo_radius_on_forward s hs x hd
  have hplus : actualS6StereoBackDen v = 2/d := by
    unfold actualS6StereoBackDen
    rw [hv]
    field_simp [hd']
    dsimp [d, actualS6StereoDen, a]
    ring
  have hminus : 1 - actualS6StereoRadius v = 2*a/d := by
    rw [hv]
    field_simp [hd']
    dsimp [d, actualS6StereoDen, a]
    ring
  have hc : actualS6StereoC v = a := by
    unfold actualS6StereoC
    rw [hminus, hplus]
    field_simp [hd']
  have hk : actualS6StereoK v = d/2 := by
    unfold actualS6StereoK
    rw [hplus]
    field_simp [hd']
  have hsa : a*s = actualS6Height (x : E7) := by
    calc
      _ = s^2 * actualS6Height (x : E7) := by dsimp [a]; ring
      _ = _ := by rw [hs, one_mul]
  have hcoef : d/2 * (2/d) = 1 := by field_simp [hd']
  change actualS6StereoBackAmbient s v = (x : E7)
  unfold actualS6StereoBackAmbient
  rw [hc, hk, smul_smul, hsa]
  change actualS6Height (x : E7) • actualS6NorthAmbient +
    (d/2) • ((2/d) • (actualS6Horiz (x : E7) : E7)) = (x : E7)
  rw [smul_smul, hcoef, one_smul, actual_s6_ambient_split]

theorem actual_s6_stereo_den_zero_iff_opposite (s : ℝ) (hs : s^2=1) (x : ActualS6) :
    actualS6StereoDen s (x : E7) = 0 ↔
      x = actualS6SignedPole (-s) (by rwa [neg_sq]) := by
  constructor
  · intro hd
    have hsa : s * actualS6Height (x : E7) = -1 := by
      unfold actualS6StereoDen at hd
      linarith
    have ha : actualS6Height (x : E7) = -s := by
      calc
        _ = s * (s * actualS6Height (x : E7)) := by rw [← mul_assoc, ← pow_two, hs, one_mul]
        _ = _ := by rw [hsa, mul_neg_one]
    have hq : actualS6ChartQ (actualS6Horiz (x : E7)) = 0 := by
      have h := actual_s6_sphere_horizontal_identity x
      rw [ha, neg_sq, hs] at h
      linarith
    have hz := (actual_s6_chart_q_zero_iff _).mp hq
    apply Subtype.ext
    change (x : E7) = (-s) • actualS6NorthAmbient
    have h := actual_s6_ambient_split (x : E7)
    rw [ha, hz] at h
    change (-s) • actualS6NorthAmbient + 0 = (x : E7) at h
    rw [add_zero] at h
    exact h.symm
  · rintro rfl
    unfold actualS6StereoDen
    rw [actual_s6_height_signed_pole, mul_neg, ← pow_two, hs, add_neg_cancel]

theorem actual_s6_stereo_forward_smooth (s : ℝ) :
    ContDiffOn ℝ ∞ (actualS6StereoForwardAmbient s) {x | actualS6StereoDen s x ≠ 0} := by
  unfold actualS6StereoForwardAmbient
  exact ((contDiff_const.contDiffOn.div (actual_s6_stereo_den_smooth s).contDiffOn
    (fun _ hx => hx))).smul actualS6Horiz.contDiff.contDiffOn

theorem actual_s6_stereo_back_smooth (s : ℝ) :
    ContDiff ℝ ∞ (actualS6StereoBackAmbient s) := by
  have hr : ContDiff ℝ ∞ actualS6StereoRadius := actual_s6_chart_q_smooth.div_const 4
  have hd : ContDiff ℝ ∞ actualS6StereoBackDen := contDiff_const.add hr
  have hdne (v : ActualS6Model) : actualS6StereoBackDen v ≠ 0 :=
    (actual_s6_stereo_back_den_pos v).ne'
  have hc : ContDiff ℝ ∞ actualS6StereoC := (contDiff_const.sub hr).div hd hdne
  have hk : ContDiff ℝ ∞ actualS6StereoK := contDiff_const.div hd hdne
  exact (hc.smul_const (s • actualS6NorthAmbient)).add
    (hk.smul (actualS6EmbeddedTangent actualS6North).subtypeL.contDiff)

def actualS6Stereo (s : ℝ) (hs : s^2=1) : OpenPartialHomeomorph ActualS6 ActualS6Model where
  toFun x := actualS6StereoForwardAmbient s (x : E7)
  invFun := actualS6StereoBack s hs
  source := {x | actualS6StereoDen s (x : E7) ≠ 0}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun v _ => by
    change actualS6StereoDen s (actualS6StereoBackAmbient s v) ≠ 0
    rw [actual_s6_stereo_same_den_on_back s hs]
    exact div_ne_zero (by norm_num) (actual_s6_stereo_back_den_pos v).ne'
  left_inv' := fun x hx => Subtype.ext (actual_s6_stereo_back_forward s hs x hx)
  right_inv' := fun v _ => actual_s6_stereo_forward_back s hs v
  open_source :=
    (isOpen_ne_fun (actual_s6_stereo_den_smooth s).continuous continuous_const).preimage
      continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun :=
    (actual_s6_stereo_forward_smooth s).continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ h => h)
  continuousOn_invFun := ((actual_s6_stereo_back_smooth s).continuous.subtype_mk
    (actual_s6_stereo_back_mem s hs)).continuousOn

theorem actual_s6_stereo_source (s : ℝ) (hs : s^2=1) :
    (actualS6Stereo s hs).source = {actualS6SignedPole (-s) (by rwa [neg_sq])}ᶜ := by
  ext x
  change actualS6StereoDen s (x : E7) ≠ 0 ↔ x ≠ actualS6SignedPole (-s) _
  exact (actual_s6_stereo_den_zero_iff_opposite s hs x).not

theorem actual_s6_stereo_target (s : ℝ) (hs : s^2=1) :
    (actualS6Stereo s hs).target = Set.univ := rfl

#print axioms actualS6StereoForwardAmbient
#print axioms actualS6StereoBackAmbient
#print axioms actual_s6_stereo_back_matches_curve
#print axioms actual_s6_stereo_back_mem
#print axioms actual_s6_stereo_same_den_on_back
#print axioms actual_s6_stereo_opposite_den_on_back
#print axioms actual_s6_stereo_forward_back
#print axioms actual_s6_stereo_radius_on_forward
#print axioms actual_s6_stereo_back_forward
#print axioms actual_s6_stereo_den_zero_iff_opposite
#print axioms actual_s6_stereo_forward_smooth
#print axioms actual_s6_stereo_back_smooth
#print axioms actualS6Stereo
#print axioms actual_s6_stereo_source
#print axioms actual_s6_stereo_target
end CannasHarness.Chapter13ActualSixSphere
