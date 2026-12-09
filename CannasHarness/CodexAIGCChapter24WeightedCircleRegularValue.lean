import CannasHarness.CodexAIGCChapter24WeightedCircleStabilizers
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Cannas da Silva (January 2006), §24.5, printed p.150, physical PDF p.158:b005.
The negative values of the actual weighted moment function are regular. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold
namespace CannasHarness.Smooth.Ch24WeightedCircle

/-- The actual Fréchet differential in the radial direction, with the printed sign. -/
theorem moment_fderiv_radial (k : ℕ) (z : ℂ × ℂ) :
    fderiv ℝ (moment k) z z = 2 * moment k z := by
  let r1 := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let i1 := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let r2 := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let i2 := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hr1 := r1.hasFDerivAt (x := z)
  have hi1 := i1.hasFDerivAt (x := z)
  have hr2 := r2.hasFDerivAt (x := z)
  have hi2 := i2.hasFDerivAt (x := z)
  have h := (((hr1.mul hr1).add (hi1.mul hi1)).const_mul (k : ℝ)).add
    ((hr2.mul hr2).add (hi2.mul hi2))
  have hp := h.const_mul (-(1 / 2 : ℝ))
  have he : moment k =
      fun p => -(1 / 2 : ℝ) * ((k : ℝ) * (r1 p * r1 p + i1 p * i1 p) +
        (r2 p * r2 p + i2 p * i2 p)) := by
    funext p
    simp only [moment, Complex.normSq_apply, r1, r2, i1, i2,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  calc
    fderiv ℝ (moment k) z z =
        fderiv ℝ (fun p => -(1 / 2 : ℝ) * ((k : ℝ) *
          (r1 p * r1 p + i1 p * i1 p) + (r2 p * r2 p + i2 p * i2 p))) z z :=
      congrArg (fun f => fderiv ℝ f z z) he
    _ = 2 * moment k z := by
      have hd := congrArg (fun L : (ℂ × ℂ) →L[ℝ] ℝ => L z) hp.fderiv
      refine hd.trans ?_
      simp only [add_apply, smul_apply, smul_eq_mul,
        moment, Complex.normSq_apply, r1, r2, i1, i2, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        Complex.imCLM_apply]
      ring

/-- Every negative value is regular for the actual manifold differential. -/
theorem moment_negative_regular (k : ℕ) (_hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    ∀ z : ℂ × ℂ, moment k z = ξ →
      Function.Surjective (mfderiv 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℝ) (moment k) z) := by
  intro z hz
  rw [mfderiv_eq_fderiv]
  change Function.Surjective (fun v : ℂ × ℂ => fderiv ℝ (moment k) z v)
  intro y
  refine ⟨(y / (2 * ξ)) • z, ?_⟩
  change (fderiv ℝ (moment k) z) ((y / (2 * ξ)) • z) = y
  rw [ContinuousLinearMap.map_smul, moment_fderiv_radial, hz, smul_eq_mul,
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (ne_of_lt hξ))]

#print axioms moment_fderiv_radial
#print axioms moment_negative_regular
end CannasHarness.Smooth.Ch24WeightedCircle
