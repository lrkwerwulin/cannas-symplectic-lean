import CannasHarness.Chapter28ActualMatchedComplexSliceReindex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualBookSlicePositiveScale
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex

variable {I J : Type} [Fintype J]

def bookComplexScale : ℂ := (Real.sqrt (2*Real.pi):ℂ)

theorem bookComplexScale_ne_zero : bookComplexScale≠0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos_of_pos (by positivity)))

/-- Positive complex-linear rescaling after true reindexing. The
real scale is specifically sqrt(2π), not inferred from dimensions
or silently identified with one. -/
def actualBookSliceReindex (e : J≃I) : (I→ℂ)≃L[ℂ](J→ℂ) :=
  (actualComplexSliceReindex e).trans
    (LinearEquiv.smulOfNeZero ℂ (J→ℂ) bookComplexScale bookComplexScale_ne_zero).toContinuousLinearEquiv

theorem actualBookSliceReindex_apply (e : J≃I) (z : I→ℂ) (j : J) :
    actualBookSliceReindex e z j=bookComplexScale*z (e j) := rfl

variable [Fintype I]

/-- The actual old book mixed chart has area (2π)⁻¹ times the
literal coordinate area. The new chart sends the ordinary
normalized slice pairing to this correctly scaled book pairing. -/
theorem actualBookSliceReindex_symplectic (e : J≃I) (x y : I→ℂ) :
    (2*Real.pi)⁻¹*actualStandardSlicePair (actualBookSliceReindex e x) (actualBookSliceReindex e y)=
      actualStandardSlicePair x y := by
  have hc : (Real.sqrt (2*Real.pi))^2=2*Real.pi := Real.sq_sqrt (by positivity)
  have hA : actualStandardSlicePair (actualBookSliceReindex e x) (actualBookSliceReindex e y)=
      (2*Real.pi)*actualStandardSlicePair x y := by
    unfold actualStandardSlicePair
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv e
    intro j
    simp only [actualBookSliceReindex_apply,bookComplexScale,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    let c := Real.sqrt (2*Real.pi)
    change (c*(x (e j)).re-0*(x (e j)).im)*(c*(y (e j)).im+0*(y (e j)).re)-
      (c*(x (e j)).im+0*(x (e j)).re)*(c*(y (e j)).re-0*(y (e j)).im)=_
    calc
      _ = c^2*((x (e j)).re*(y (e j)).im-(x (e j)).im*(y (e j)).re) := by ring
      _ = _ := by rw [show c^2=2*Real.pi from hc]
  rw [hA,←mul_assoc,inv_mul_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero),one_mul]

def actualBookNormalizedSliceMoment {K V : Type} [Fintype K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : K→(V→L[ℝ]ℝ)) (z : K→ℂ) : V→L[ℝ]ℝ :=
  ∑ k,(-Complex.normSq (z k)/2) • n k

/-- The same positive scaling gives exactly the original negative
quadratic moment on the same individual primitive normals, with
the chart formula -||w||²/2 rather than the original -π||z||². -/
theorem actualBookSliceReindex_preserves_moment {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : J≃I) (n : I→(V→L[ℝ]ℝ)) (m : J→(V→L[ℝ]ℝ))
    (hNorm : ∀ j,m j=n (e j)) (z : I→ℂ) :
    actualBookNormalizedSliceMoment m (actualBookSliceReindex e z)=actualStandardSliceMoment n z := by
  unfold actualBookNormalizedSliceMoment actualStandardSliceMoment
  apply Fintype.sum_equiv e
  intro j
  rw [hNorm,actualBookSliceReindex_apply,bookComplexScale,Complex.normSq_mul,
    Complex.normSq_ofReal,←pow_two,Real.sq_sqrt (by positivity : 0≤2*Real.pi)]
  apply congrArg (fun a : ℝ↦a • n (e j))
  ring

omit [Fintype I] in
/-- The positive scaling commutes with each genuine marked
character, so does not alter any stabilizer phase. -/
theorem actualBookSliceReindex_intertwines {H : Type} [Monoid H]
    (e : J≃I) (χ : I→H→*Circle) (ψ : J→H→*Circle)
    (h : ∀ j, ψ j=χ (e j)) (g : H) (z : I→ℂ) :
    actualBookSliceReindex e (actualComplexSliceCharacterAction χ g z)=
      actualComplexSliceCharacterAction ψ g (actualBookSliceReindex e z) := by
  funext j
  change actualBookSliceReindex e (actualComplexSliceCharacterAction χ g z) j=
    (ψ j g:ℂ)*actualBookSliceReindex e z j
  rw [actualBookSliceReindex_apply,actualBookSliceReindex_apply]
  change bookComplexScale*((χ (e j) g:ℂ)*z (e j))=
    (ψ j g:ℂ)*(bookComplexScale*z (e j))
  rw [h j]
  ring

end CannasHarness.Chapter28ActualBookSlicePositiveScale
