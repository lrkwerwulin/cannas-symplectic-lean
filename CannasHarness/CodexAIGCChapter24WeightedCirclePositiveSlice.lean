import CannasHarness.CodexAIGCChapter24WeightedCircleEllipsoidManifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Cannas §24.5, p.150/PDF158:b005: the positive first-coordinate gauge
and its exact residual circle-root action on the actual level. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch24WeightedCircle

abbrev SliceDisk (ξ : ℝ) := {w : ℂ // Complex.normSq w < -2 * ξ}

/-- Positive real radius of the fixed first coordinate. -/
def sliceRadius (k : ℕ) (ξ : ℝ) (w : ℂ) :=
  Real.sqrt ((-2 * ξ - Complex.normSq w) / (k : ℝ))

theorem sliceRadius_pos (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (w : SliceDisk ξ) :
    0 < sliceRadius k ξ w :=
  Real.sqrt_pos.2 (div_pos (sub_pos.mpr w.property) (by exact_mod_cast (show 0 < k by omega)))

private theorem sliceRadius_sq (k : ℕ) (_hk : 2 ≤ k) (ξ : ℝ) (w : SliceDisk ξ) :
    (sliceRadius k ξ w) ^ 2 = (-2 * ξ - Complex.normSq w) / k :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr w.property.le) (Nat.cast_nonneg k))

/-- Literal gauge disk in the actual weighted level. -/
def positiveSlice (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (w : SliceDisk ξ) : NegativeLevel k ξ := by
  refine ⟨(↑(sliceRadius k ξ w), w.val), ?_⟩
  unfold moment
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [Complex.normSq_ofReal]
  rw [← pow_two, sliceRadius_sq k hk ξ w]
  field_simp
  ring

/-- The induced orbit relation on the literal disk slice is exactly that
of the subgroup of k-th roots of unity, acting by multiplication. -/
theorem positiveSlice_orbit_iff (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (w v : SliceDisk ξ) :
    (∃ g : Circle, (action k).smul g (positiveSlice k hk ξ w).val =
      (positiveSlice k hk ξ v).val) ↔
    ∃ g : Circle, g ^ k = 1 ∧ (g : ℂ) * w.val = v.val := by
  have radius_eq (g : Circle) (hv : (g : ℂ) * w.val = v.val) :
      sliceRadius k ξ w.val = sliceRadius k ξ v.val := by
    have he := congrArg Complex.normSq hv
    simp only [map_mul,Circle.normSq_coe,one_mul] at he
    unfold sliceRadius
    rw [he]
  constructor
  · rintro ⟨g,hg⟩
    have hv : (g : ℂ) * w.val = v.val := congrArg Prod.snd hg
    have hz : (↑(sliceRadius k ξ w) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (sliceRadius_pos k hk ξ w))
    have h1 := congrArg Prod.fst hg
    change (g : ℂ) ^ k * ↑(sliceRadius k ξ w) = ↑(sliceRadius k ξ v) at h1
    rw [← radius_eq g hv] at h1
    refine ⟨g,?_ ,hv⟩
    apply Circle.coe_eq_one.mp
    rw [Circle.coe_pow]
    exact mul_right_cancel₀ hz (h1.trans (one_mul _).symm)
  · rintro ⟨g,hg,hv⟩
    refine ⟨g,Prod.ext ?_ hv⟩
    change (g : ℂ) ^ k * ↑(sliceRadius k ξ w) = ↑(sliceRadius k ξ v)
    rw [← Circle.coe_pow, hg, Circle.coe_one, one_mul, radius_eq g hv]

/-- Every point with nonzero first coordinate has a representative on the disk. -/
theorem positiveSlice_hits (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ)
    (z : NegativeLevel k ξ) (hz : z.val.1 ≠ 0) :
    ∃ (w : SliceDisk ξ) (g : Circle), (action k).smul g (positiveSlice k hk ξ w).val = z.val := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr : 0 < ‖z.val.1‖ := norm_pos_iff.mpr hz
  let phase : Circle := ⟨z.val.1 / (‖z.val.1‖ : ℂ), by
    change z.val.1 / (‖z.val.1‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact div_self hr.ne'⟩
  obtain ⟨t,ht⟩ := Circle.exp_surjective phase
  let g : Circle := Circle.exp (t / k)
  have hpow : g ^ k = phase := by
    unfold g
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hkR.ne', ht]
  let w₀ := (↑g⁻¹ : ℂ) * z.val.2
  have hnorm : Complex.normSq w₀ = Complex.normSq z.val.2 := by
    simp only [w₀,map_mul,Circle.normSq_coe,one_mul]
  have hl := z.property
  change -((k : ℝ) * Complex.normSq z.val.1 + Complex.normSq z.val.2) / 2 = ξ at hl
  have hterm : 0 < (k : ℝ) * Complex.normSq z.val.1 :=
    mul_pos hkR (Complex.normSq_pos.mpr hz)
  let w : SliceDisk ξ := ⟨w₀, by rw [hnorm]; linarith⟩
  have he : sliceRadius k ξ w = ‖z.val.1‖ := by
    apply (sq_eq_sq₀ (sliceRadius_pos k hk ξ w).le hr.le).mp
    rw [sliceRadius_sq k hk ξ w, ← Complex.normSq_eq_norm_sq]
    change (-2 * ξ - Complex.normSq w₀) / (k : ℝ) = Complex.normSq z.val.1
    rw [hnorm, div_eq_iff hkR.ne']
    linarith
  refine ⟨w,g,Prod.ext ?_ ?_⟩
  · change (g : ℂ)^k * ↑(sliceRadius k ξ w) = z.val.1
    rw [he, ← Circle.coe_pow, hpow]
    change z.val.1 / (‖z.val.1‖ : ℂ) * (‖z.val.1‖ : ℂ) = z.val.1
    exact div_mul_cancel₀ _ (by exact_mod_cast hr.ne')
  · change (g : ℂ) * ((↑g⁻¹ : ℂ) * z.val.2) = z.val.2
    rw [Circle.coe_inv, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero g), one_mul]

#print axioms positiveSlice
#print axioms positiveSlice_orbit_iff
#print axioms positiveSlice_hits
end CannasHarness.Smooth.Ch24WeightedCircle
