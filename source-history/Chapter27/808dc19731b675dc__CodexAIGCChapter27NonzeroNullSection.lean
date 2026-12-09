import CannasHarness.CodexAIGCChapter27CriticalChartTransport

set_option autoImplicit false
set_option warningAsError true
open Set

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def nonzeroNullSection (u : E) (v : F) (t : ℝ) : E × F :=
  (Real.sqrt ((‖u‖ ^ 2 + t) / ‖u‖ ^ 2) • u, v)

omit [NormedSpace ℝ F] in
theorem continuous_nonzeroNullSection (u : E) (v : F) :
    Continuous (nonzeroNullSection u v) :=
  ((Real.continuous_sqrt.comp ((continuous_const.add continuous_id).div_const _)).smul
    continuous_const).prodMk continuous_const

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem nonzeroNullSection_zero {u : E} (hu : u ≠ 0) (v : F) :
    nonzeroNullSection u v 0 = (u,v) := by
  have hn : ‖u‖^2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hu) (2 : ℕ)).ne'
  simp [nonzeroNullSection,hn]

omit [NormedSpace ℝ F] in
theorem nonzeroNullSection_mem {rp rm t : ℝ} {u : E} {v : F} (hu : u ≠ 0)
    (hv : ‖v‖ < rm) (hnull : quadraticHeight (u,v) = 0)
    (hlo : 0 ≤ ‖u‖^2 + t) (hhi : ‖u‖^2 + t < rp^2) (hrp : 0 < rp) :
    nonzeroNullSection u v t ∈ boxSlice rp rm t := by
  let q := Real.sqrt ((‖u‖^2 + t) / ‖u‖^2)
  have hd : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) _
  have hq : q^2 = (‖u‖^2 + t) / ‖u‖^2 := Real.sq_sqrt (div_nonneg hlo hd.le)
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  have hnorm : ‖q • u‖^2 = ‖u‖^2 + t := by
    rw [norm_smul, Real.norm_of_nonneg hq₀, mul_pow, hq, div_mul_cancel₀ _ hd.ne']
  have hnorm' : ‖q • u‖ = Real.sqrt (‖u‖^2 + t) := by
    rw [← hnorm,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_,hv,?_⟩
  · change ‖q • u‖ < rp
    rw [hnorm']
    exact (Real.sqrt_lt hlo hrp.le).mpr hhi
  · change ‖q • u‖^2 - ‖v‖^2 = t
    change ‖u‖^2 - ‖v‖^2 = 0 at hnull
    linarith only [hnorm,hnull]

end CannasHarness.Smooth.Ch27QuadraticSlice
