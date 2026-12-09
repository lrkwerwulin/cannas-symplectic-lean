import CannasHarness.CodexAIGCChapter27SignedCoordinateParity

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27NormalWeightRescale

open scoped BigOperators

/-- Rescale each genuine nonzero spectral coordinate by
the positive square root of its absolute half-Hessian coefficient. -/
theorem exists_linearEquiv_signed_rescale {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (e : E ≃ₗ[ℝ] (ι → ℝ))
    (w : ι → ℝ) (hw : ∀ i, w i ≠ 0) :
    ∃ f : E ≃ₗ[ℝ] (ι → ℝ), ∀ x,
      (∑ i, w i * (e x i)^2) =
        ∑ i, (if 0 < w i then (1 : ℝ) else -1) * (f x i)^2 := by
  let s : ι → ℝ := fun i ↦ Real.sqrt (|w i|)
  have hs (i : ι) : s i ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 (hw i))).ne'
  have hss (i : ι) : (s i)^2 = |w i| := Real.sq_sqrt (abs_nonneg _)
  let a : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    LinearEquiv.piCongrRight (fun i ↦ LinearEquiv.smulOfNeZero ℝ ℝ (s i) (hs i))
  refine ⟨e.trans a, fun x ↦ Finset.sum_congr rfl ?_⟩
  intro i _
  change w i * (e x i)^2 = (if 0 < w i then 1 else -1) * (s i * e x i)^2
  rw [mul_pow, hss]
  by_cases hi : 0 < w i
  · simp [hi, abs_of_pos hi]
  · rw [if_neg hi, abs_of_nonpos (le_of_not_gt hi)]
    ring
end CannasHarness.Smooth.Ch27NormalWeightRescale
