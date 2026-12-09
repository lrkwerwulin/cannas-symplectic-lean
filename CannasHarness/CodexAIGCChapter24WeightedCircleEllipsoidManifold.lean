import CannasHarness.CodexAIGCChapter24WeightedCircleRegularValue
import CannasHarness.CodexAIGCChapter23ClosedRegularFiber
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Cannas da Silva (January 2006), §24.5, printed p.150, physical p.158:b005.
The literal negative weighted level is a dimension-three closed smooth
submanifold, using the project's existing independently built regular-fiber atlas. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24WeightedCircle
open Ch23MomentImage

theorem moment_contMDiff (k : ℕ) : ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℝ) ∞ (moment k) := by
  apply ContDiff.contMDiff
  let r1 := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let i1 := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let r2 := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let i2 := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hr1 : ContDiff ℝ ∞ r1 := r1.contDiff
  have hi1 : ContDiff ℝ ∞ i1 := i1.contDiff
  have hr2 : ContDiff ℝ ∞ r2 := r2.contDiff
  have hi2 : ContDiff ℝ ∞ i2 := i2.contDiff
  have hp := ((contDiff_const (c := (k : ℝ))).mul ((hr1.mul hr1).add (hi1.mul hi1))).add
    ((hr2.mul hr2).add (hi2.mul hi2))
  have hq := (contDiff_const (c := -(1 / 2 : ℝ))).mul hp
  have he : moment k =
      fun p => -(1 / 2 : ℝ) * ((k : ℝ) * (r1 p * r1 p + i1 p * i1 p) +
        (r2 p * r2 p + i2 p * i2 p)) := by
    funext p
    simp only [moment, Complex.normSq_apply, r1, r2, i1, i2, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [he]
  exact hq

abbrev NegativeLevel (k : ℕ) (ξ : ℝ) := {z : ℂ × ℂ // moment k z = ξ}

abbrev EllipsoidModel :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℂ × ℂ) - Module.finrank ℝ ℝ))

theorem ellipsoidModel_finrank : Module.finrank ℝ EllipsoidModel = 3 := by
  simp [EllipsoidModel, Module.finrank_prod, Complex.finrank_real_complex]

private theorem negativeLevel_regular (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    ∀ p : NegativeLevel k ξ,
      Function.Surjective (mfderiv 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℝ) (moment k) p.val) :=
  fun p => moment_negative_regular k hk ξ hξ p.val p.property

/-- The original level itself, with the project's regular-fiber atlas
and its actual inclusion as a proper injective smooth immersion. -/
def negativeLevel_closedSubmanifold (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    letI := regularFiberChartedSpace (E := ℂ × ℂ) (moment k) ξ
      (moment_contMDiff k) (negativeLevel_regular k hk ξ hξ)
    letI := regularFiberIsManifold (E := ℂ × ℂ) (moment k) ξ
      (moment_contMDiff k) (negativeLevel_regular k hk ξ hξ)
    ClosedSubmanifold EllipsoidModel (NegativeLevel k ξ) (ℂ × ℂ) (ℂ × ℂ) :=
  regularFiberClosedSubmanifold (E := ℂ × ℂ) (moment k) ξ
    (moment_contMDiff k) (negativeLevel_regular k hk ξ hξ)

#print axioms moment_contMDiff
#print axioms ellipsoidModel_finrank
#print axioms negativeLevel_closedSubmanifold
end CannasHarness.Smooth.Ch24WeightedCircle
