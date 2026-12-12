import CannasHarness.Chapter19ActualVariationByParts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19ShortIntervalPoincare

/-- Native scalar Cauchy-Schwarz on an actual interval, obtained from the
integral of a nonnegative variance; no L2 inequality is supplied. -/
theorem sq_integral_le_length_integral_sq (g : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * (∫ t in a..b, (g t) ^ 2) := by
  let P := ∫ t in a..b, g t
  let k := P / (b - a)
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun t => (g t) ^ 2) volume a b := (hg.pow 2).intervalIntegrable_of_Icc hab.le
  have h0 : 0 ≤ ∫ t in a..b, (g t - k) ^ 2 := intervalIntegral.integral_nonneg hab.le (fun t _ => sq_nonneg (g t - k))
  have heq : (∫ t in a..b, (g t - k) ^ 2) = (∫ t in a..b, (g t) ^ 2) - 2 * k * P + (b - a) * k ^ 2 := by
    calc
      _ = ∫ t in a..b, (g t) ^ 2 - (2 * k) * g t + k ^ 2 := intervalIntegral.integral_congr (fun _ _ => by ring)
      _ = _ := by
        rw [intervalIntegral.integral_add (hi2.sub (hi.const_mul (2 * k))) intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 (hi.const_mul (2 * k)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        rfl
  have halgebra : (∫ t in a..b, (g t) ^ 2) - 2 * k * P + (b - a) * k ^ 2 =
      (∫ t in a..b, (g t) ^ 2) - P ^ 2 / (b - a) := by
    dsimp [k]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    ring
  rw [heq, halgebra] at h0
  have h := (div_le_iff₀ (sub_pos.mpr hab)).mp (sub_nonneg.mp h0)
  dsimp [P] at h
  nlinarith

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

/-- Genuine endpoint-zero vector curve point bound by its actual full
interval velocity energy. This uses native vector FTC and the proved
scalar Cauchy-Schwarz, not a Poincare/Wirtinger premise. -/
theorem endpoint_norm_sq_le_energy (u : ℝ → A) (a b t : ℝ) (hab : a < b)
    (hu : ContDiffOn ℝ ∞ u (Icc a b)) (ha : u a = 0) (ht : t ∈ Icc a b) :
    ‖u t‖ ^ 2 ≤ (b - a) * (∫ s in a..b, ‖derivWithin u (Icc a b) s‖ ^ 2) := by
  let v := derivWithin u (Icc a b)
  have hv : ContinuousOn v (Icc a b) := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hiat : IntervalIntegrable v volume a t := (hv.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hnat : IntervalIntegrable (fun s => ‖v s‖) volume a t := hiat.norm
  have hntb : IntervalIntegrable (fun s => ‖v s‖) volume t b :=
    ((hv.norm.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2)
  have hFTC : (∫ s in a..t, v s) = u t - u a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hu.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)) ?_ hiat
    intro s hs
    have hfull : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    exact ((hu.differentiableOn (by simp) s hfull).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hN : ‖u t‖ ≤ ∫ s in a..t, ‖v s‖ := by
    have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := v) ht.1
    simpa only [hFTC, ha, sub_zero] using h
  have hpositive : 0 ≤ ∫ s in t..b, ‖v s‖ := intervalIntegral.integral_nonneg ht.2 (fun _ _ => norm_nonneg _)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hnat hntb
  have hbound : ‖u t‖ ≤ ∫ s in a..b, ‖v s‖ := by linarith
  have hC := sq_integral_le_length_integral_sq (fun s => ‖v s‖) a b hab hv.norm
  have hP : 0 ≤ ∫ s in a..b, ‖v s‖ := intervalIntegral.integral_nonneg hab.le (fun _ _ => norm_nonneg _)
  change ‖u t‖ ^ 2 ≤ (b - a) * (∫ s in a..b, ‖v s‖ ^ 2)
  nlinarith [norm_nonneg (u t)]

/-- A native coarse L2 Poincare inequality, sufficient for SHORT-TIME
minimum arguments. Constant (b-a)^2, not the printed optimal (b-a)^2/pi^2;
no claim to have proved the sharp Wirtinger inequality. -/
theorem coarse_poincare (u : ℝ → A) (a b : ℝ) (hab : a < b)
    (hu : ContDiffOn ℝ ∞ u (Icc a b)) (ha : u a = 0) :
    (∫ t in a..b, ‖u t‖ ^ 2) ≤ (b - a) ^ 2 * (∫ t in a..b, ‖derivWithin u (Icc a b) t‖ ^ 2) := by
  have hi : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume a b :=
    (hu.continuousOn.norm.pow 2).intervalIntegrable_of_Icc hab.le
  have h := intervalIntegral.integral_mono_on hab.le hi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (b - a) * (∫ s in a..b, ‖derivWithin u (Icc a b) s‖ ^ 2)) volume a b)
    (fun t ht => endpoint_norm_sq_le_energy u a b t hab hu ha ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  nlinarith

#print axioms sq_integral_le_length_integral_sq
#print axioms endpoint_norm_sq_le_energy
#print axioms coarse_poincare
end CannasHarness.Variation.Ch19ShortIntervalPoincare
