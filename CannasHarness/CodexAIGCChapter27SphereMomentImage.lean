import CannasHarness.CodexAIGCChapter22SphereMoment

/-! Cannas da Silva §27.3 PDF180:b002 (also §30.3's round sphere example):
the normalized moment polytope of the actual native round sphere is [-1,1].
No projective-space identification is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Smooth.Ch21SphereRotation
open Metric Set Ch18Pendulum Ch27CP1Moment

private theorem sum_sq (x : Sphere) :
    x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
  have h := congrArg (fun r : ℝ ↦ r ^ 2) (mem_sphere_zero_iff_norm.mp x.property)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h

/-- Exactly the full interval, not just convexity or a bound. For each
height the witness is the actual point on the closed right meridian. -/
theorem range_height : Set.range height = Set.Icc (-1 : ℝ) 1 := by
  ext h
  constructor
  · rintro ⟨x, rfl⟩
    have hx := sum_sq x
    have hsq : x.val 2 ^ 2 ≤ 1 := by
      nlinarith only [hx, sq_nonneg (x.val 0), sq_nonneg (x.val 1)]
    have habs : |x.val 2| ≤ 1 := by
      apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
      simpa only [sq_abs, one_pow] using hsq
    exact abs_le.mp habs
  · intro hh
    have habs : |h| ≤ 1 := abs_le.mpr hh
    have hsq : h ^ 2 ≤ 1 := by
      have hh' := (sq_le_sq₀ (abs_nonneg h) zero_le_one).mpr habs
      simpa only [sq_abs, one_pow] using hh'
    let x : Ambient := WithLp.toLp 2 ![Real.sqrt (1 - h^2), 0, h]
    have hx : x ∈ sphere (0 : Ambient) 1 := by
      rw [mem_sphere_zero_iff_norm]
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, one_pow]
      change Real.sqrt (1 - h^2) ^ 2 + (0 : ℝ) ^ 2 + h ^ 2 = 1
      rw [Real.sq_sqrt (sub_nonneg.mpr hsq)]
      ring
    exact ⟨⟨x, hx⟩, rfl⟩

/-- This is the scalar image of the genuine map from Definition 22.1,
using the printed angular generator to identify the dual with the real line. -/
theorem range_sphereMoment_at_generator :
    Set.range (fun x ↦ sphereMomentMap x cp1CircleGenerator) = Set.Icc (-1 : ℝ) 1 := by
  simp only [sphereMomentMap_apply_generator]
  exact range_height

#print axioms range_height
#print axioms range_sphereMoment_at_generator
end CannasHarness.Smooth.Ch21SphereRotation
