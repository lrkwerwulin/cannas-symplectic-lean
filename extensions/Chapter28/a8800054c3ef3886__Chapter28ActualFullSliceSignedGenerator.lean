import CannasHarness.Chapter28ActualMatchedComplexSliceReindex

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
open Function
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualFullSliceSignedGenerator
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex

variable {K W : Type} [Fintype K] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Exact derivative of the real period-one parameter in the
genuine complex coordinate of the literal stock Circle. -/
theorem actualSignedStockCircle_complex_derivative (r : ℝ) :
    HasDerivAt (fun t:ℝ↦(Circle.exp (2*Real.pi*r*t):ℂ))
      (((2*Real.pi*r:ℝ):ℂ)*Complex.I) 0 := by
  have h := ((((hasDerivAt_id (0:ℝ)).const_mul (2*Real.pi*r)).ofReal_comp).mul_const Complex.I).cexp
  simpa [Circle.coe_exp] using h

/-- An actual differentiated slice orbit with true diagonal
characters has the exact signed symplectic pairing of its
native derivative. The factor is -2π, with no basis-dependent
positive sign or norm normalization assumption. -/
theorem actualSlicePhaseDerivative_signedPair
    (F : W≃L[ℝ](K→ℂ)) (a : K→ℝ) (g : ℝ→W) (w d : W)
    (hg : HasDerivAt g d 0)
    (he : ∀ (t:ℝ)(k:K),F (g t) k=(Circle.exp (2*Real.pi*a k*t):ℂ)*F w k) :
    actualStandardSlicePair (F d) (F w)=-(2*Real.pi)*(∑ k,a k*Complex.normSq (F w k)) := by
  have hj (k:K) : F d k=((((2*Real.pi*a k:ℝ):ℂ)*Complex.I)*F w k) := by
    let A : W→L[ℝ]ℂ := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : K↦ℂ) k).comp F.toContinuousLinearMap
    have hD : HasDerivAt (fun t:ℝ↦F (g t) k) (F d k) 0 :=
      A.hasFDerivAt.comp_hasDerivAt (0:ℝ) hg
    rw [funext (fun t↦he t k)] at hD
    exact hD.unique ((actualSignedStockCircle_complex_derivative (a k)).mul_const (F w k))
  unfold actualStandardSlicePair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hj]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.normSq_apply]
  ring

/-- Positive primitive rates give nonpositive entire slice
pairing, including degenerate zero-weight subspaces. -/
theorem actualSlicePhaseDerivative_nonpositive_of_nonneg_rates
    (F : W≃L[ℝ](K→ℂ)) (a : K→ℝ) (g : ℝ→W) (w d : W)
    (hg : HasDerivAt g d 0)
    (he : ∀ (t:ℝ)(k:K),F (g t) k=(Circle.exp (2*Real.pi*a k*t):ℂ)*F w k)
    (ha : ∀ k,0≤a k) :
    actualStandardSlicePair (F d) (F w)≤0 := by
  rw [actualSlicePhaseDerivative_signedPair F a g w d hg he]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (le_of_lt Real.pi_pos)))
    (Finset.sum_nonneg (fun k _↦mul_nonneg (ha k) (Complex.normSq_nonneg _)))

end CannasHarness.Chapter28ActualFullSliceSignedGenerator
