import CannasHarness.CodexAIGCChapter24NativeWeightedProjective
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The original finite-dimensional weighted circle action and its
negative moment function satisfy the genuine Hamiltonian coordinate
identity, and the actual differential is surjective at each point
of every negative level. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open Set
open scoped BigOperators ContDiff

namespace CannasHarness.Smooth.Ch24WeightedProjective

variable {ι : Type*} [Fintype ι] (k : ι → ℕ)

abbrev weightedRe (i : ι) : (ι → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

abbrev weightedIm (i : ι) : (ι → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj i)

/-- The actual Fréchet derivative at every point of the original
ambient weighted moment function. -/
theorem weightedMoment_fderiv (z v : ι → ℂ) :
    fderiv ℝ (weightedMoment k) z v =
      -∑ i, (k i : ℝ) * ((z i).re * (v i).re + (z i).im * (v i).im) := by
  classical
  let a := fun (i : ι) (w : ι → ℂ) ↦ (k i : ℝ) *
    (weightedRe i w * weightedRe i w + weightedIm i w * weightedIm i w)
  let A := fun i ↦ (k i : ℝ) •
    ((weightedRe i z • weightedRe i + weightedRe i z • weightedRe i) +
      (weightedIm i z • weightedIm i + weightedIm i z • weightedIm i))
  have ha (i : ι) : HasFDerivAt (a i) (A i) z := by
    have hp := (weightedRe i).hasFDerivAt (x := z)
    have hq := (weightedIm i).hasFDerivAt (x := z)
    exact (((hp.mul hp).add (hq.mul hq)).const_mul (k i : ℝ))
  have hs := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ ha i)).const_mul (-(1/2):ℝ)
  have he : weightedMoment k = fun w ↦ (-(1/2):ℝ) * ∑ i, a i w := by
    funext w
    change -(∑ i, (k i : ℝ) * ‖w i‖^2) / 2 = _
    rw [show (∑ i, (k i : ℝ) * ‖w i‖^2) = ∑ i, a i w by
      apply Finset.sum_congr rfl
      intro i _
      simp only [a,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
        Complex.reCLM_apply,Complex.imCLM_apply,Complex.sq_norm,Complex.normSq_apply]]
    ring
  rw [he,hs.fderiv]
  simp only [smul_apply,sum_apply,
    smul_eq_mul]
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [A,smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
  ring

/-- Real coordinate expression of the constant standard symplectic
pairing, with the same dx ∧ dy convention as in the book. -/
def weightedStandardPairing (u v : ι → ℂ) : ℝ :=
  ∑ i, ((u i).re * (v i).im - (u i).im * (v i).re)

/-- The actual orbit velocity at the true angle parameter zero. -/
theorem weightedOrbitVelocity (z : ι → ℂ) :
    deriv (fun t : ℝ ↦ weightedScale k ((Circle.exp t : Circle) : ℂ) z) 0 =
      fun i ↦ (k i : ℂ) * Complex.I * z i := by
  have ha := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
  have hb : HasDerivAt (fun t : ℝ ↦ ((Circle.exp t : Circle) : ℂ)) Complex.I 0 := by
    simpa only [Circle.coe_exp,Complex.ofRealCLM_apply,Complex.ofReal_one,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,one_mul] using ha
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [weightedScale,Pi.pow_apply,Circle.exp_zero,Circle.coe_one,one_pow,mul_one,one_mul] using
    (hb.pow (k i)).mul_const (z i)

/-- The actual signed Hamiltonian identity on ℂ^n. -/
theorem weightedMoment_hamiltonian_identity (z v : ι → ℂ) :
    fderiv ℝ (weightedMoment k) z v =
      weightedStandardPairing (deriv
        (fun t : ℝ ↦ weightedScale k ((Circle.exp t : Circle) : ℂ) z) 0) v := by
  rw [weightedMoment_fderiv,weightedOrbitVelocity,weightedStandardPairing,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- Every negative value is regular for all the positive-weight
actions, in the literal surjectivity-of-differential sense. -/
theorem weightedMoment_negativeValue_regular {ξ : ℝ} (hξ : ξ < 0) (z : WeightedMomentLevel k ξ) :
    Function.Surjective (fderiv ℝ (weightedMoment k) z.val) := by
  let L := fderiv ℝ (weightedMoment k) z.val
  have hE : L z.val = 2 * ξ := by
    change fderiv ℝ (weightedMoment k) z.val z.val = 2 * ξ
    rw [weightedMoment_fderiv]
    have h : (∑ i, (k i : ℝ) * ((z.val i).re * (z.val i).re + (z.val i).im * (z.val i).im)) =
        weightedEnergy k z.val := by
      unfold weightedEnergy
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.sq_norm,Complex.normSq_apply]
    rw [h,(weightedMoment_energy_iff k z.val ξ).mp z.property]
    ring
  have hn : L z.val ≠ 0 := by
    rw [hE]
    exact mul_ne_zero (by norm_num) hξ.ne
  intro t
  refine ⟨(t / (L z.val)) • z.val,?_⟩
  change L ((t / (L z.val)) • z.val) = t
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]

end CannasHarness.Smooth.Ch24WeightedProjective
