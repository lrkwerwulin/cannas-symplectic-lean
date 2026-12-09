import CannasHarness.CodexAIGCChapter29NativeHirzebruchLevel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual Fréchet differential and regularity of the two-circle level, rather
than just the linear weight or facet diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 425000
noncomputable section

open Set
open scoped Topology

namespace CannasHarness.Delzant.Ch29Hirzebruch

def firstCoord (i : Fin 2) : HirzAmbient →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ HirzPair HirzPair)

def secondCoord (i : Fin 2) : HirzAmbient →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ HirzPair HirzPair)

def sqNormDifferential (C : HirzAmbient →L[ℝ] ℂ) (z : HirzAmbient) :
    HirzAmbient →L[ℝ] ℝ :=
  let r := Complex.reCLM.comp C
  let i := Complex.imCLM.comp C
  (r z • r + r z • r) + (i z • i + i z • i)

private theorem hasFDerivAt_sqNorm (C : HirzAmbient →L[ℝ] ℂ) (z : HirzAmbient) :
    HasFDerivAt (fun p ↦ Complex.normSq (C p)) (sqNormDifferential C z) z := by
  let r := Complex.reCLM.comp C
  let i := Complex.imCLM.comp C
  have hr := r.hasFDerivAt (x := z)
  have hi := i.hasFDerivAt (x := z)
  exact (hr.mul hr).add (hi.mul hi)

theorem sqNormDifferential_apply (C : HirzAmbient →L[ℝ] ℂ) (z v : HirzAmbient) :
    sqNormDifferential C z v =
      2 * ((C z).re*(C v).re + (C z).im*(C v).im) := by
  simp only [sqNormDifferential,add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply]
  ring

def hirzConstraintLinear (n : ℕ) (z : HirzAmbient) :
    HirzAmbient →L[ℝ] (ℝ × ℝ) :=
  (sqNormDifferential (firstCoord 0) z + sqNormDifferential (firstCoord 1) z).prod
    (sqNormDifferential (secondCoord 0) z + sqNormDifferential (secondCoord 1) z +
      (n:ℝ) • sqNormDifferential (firstCoord 0) z)

theorem hirzConstraint_hasFDerivAt (n : ℕ) (z : HirzAmbient) :
    HasFDerivAt (hirzConstraint n) (hirzConstraintLinear n z) z := by
  have hu := ((hasFDerivAt_sqNorm (firstCoord 0) z).add
    (hasFDerivAt_sqNorm (firstCoord 1) z)).sub_const 1
  have hv := (((hasFDerivAt_sqNorm (secondCoord 0) z).add (hasFDerivAt_sqNorm (secondCoord 1) z)).add
      ((hasFDerivAt_sqNorm (firstCoord 0) z).const_mul (n:ℝ))).sub_const ((n:ℝ)+1)
  exact hu.prodMk hv

theorem sqNormDifferential_smul (C : HirzAmbient →L[ℝ] ℂ)
    (z v : HirzAmbient) (a : ℝ) (h : C v = C z) :
    sqNormDifferential C z (a • v) = 2 * a * Complex.normSq (C z) := by
  rw [sqNormDifferential_apply,map_smul,h,Complex.normSq_apply]
  rw [Complex.smul_re,Complex.smul_im]
  simp only [smul_eq_mul]
  ring

theorem sqNormDifferential_zero (C : HirzAmbient →L[ℝ] ℂ)
    (z v : HirzAmbient) (a : ℝ) (h : C v = 0) :
    sqNormDifferential C z (a • v) = 0 := by
  rw [sqNormDifferential_apply,map_smul,h,smul_zero]
  simp

/-- The actual differential is onto at every point of the literal
zero level. The radial columns are triangular; the base pair has
strictly positive energy everywhere. -/
theorem hirzConstraint_regular (n : ℕ) (z : HirzLevel n) :
    Function.Surjective (fderiv ℝ (hirzConstraint n) z.val) := by
  rw [(hirzConstraint_hasFDerivAt n z.val).fderiv]
  intro b
  let u : HirzAmbient := (z.val.1,0)
  let v : HirzAmbient := (0,z.val.2)
  let a := b.1 / 2
  let c := (b.2 - (n:ℝ)*(b.1*Complex.normSq (z.val.1 0))) /
    (2*hirzEnergy z.val.2)
  refine ⟨a • u + c • v,?_⟩
  have hf (j : Fin 2) : firstCoord j u = firstCoord j z.val := rfl
  have hf' (j : Fin 2) : firstCoord j v = 0 := rfl
  have hs (j : Fin 2) : secondCoord j v = secondCoord j z.val := rfl
  have hs' (j : Fin 2) : secondCoord j u = 0 := rfl
  have hE := hirzLevel_energy₁ n z
  have hpos := hirzLevel_energy₂_pos n z
  have hc : c*(2*hirzEnergy z.val.2) =
      b.2-(n:ℝ)*(b.1*Complex.normSq (z.val.1 0)) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hpos.ne')
  rw [map_add]
  apply Prod.ext
  · change (sqNormDifferential (firstCoord 0) z.val (a • u) +
      sqNormDifferential (firstCoord 1) z.val (a • u)) +
      (sqNormDifferential (firstCoord 0) z.val (c • v) +
      sqNormDifferential (firstCoord 1) z.val (c • v)) = b.1
    rw [sqNormDifferential_smul _ _ _ _ (hf 0),sqNormDifferential_smul _ _ _ _ (hf 1),
      sqNormDifferential_zero _ _ _ _ (hf' 0),sqNormDifferential_zero _ _ _ _ (hf' 1)]
    change (2*a*Complex.normSq (z.val.1 0)+2*a*Complex.normSq (z.val.1 1))+(0+0)=b.1
    rw [← mul_add,show (Complex.normSq (z.val.1 0)+Complex.normSq (z.val.1 1))=1 from hE]
    dsimp only [a]
    ring
  · change ((sqNormDifferential (secondCoord 0) z.val (a • u) +
        sqNormDifferential (secondCoord 1) z.val (a • u)) +
        (n:ℝ)*sqNormDifferential (firstCoord 0) z.val (a • u)) +
      ((sqNormDifferential (secondCoord 0) z.val (c • v) +
        sqNormDifferential (secondCoord 1) z.val (c • v)) +
        (n:ℝ)*sqNormDifferential (firstCoord 0) z.val (c • v)) = b.2
    rw [sqNormDifferential_zero _ _ _ _ (hs' 0),sqNormDifferential_zero _ _ _ _ (hs' 1),
      sqNormDifferential_smul _ _ _ _ (hf 0),sqNormDifferential_smul _ _ _ _ (hs 0),
      sqNormDifferential_smul _ _ _ _ (hs 1),sqNormDifferential_zero _ _ _ _ (hf' 0)]
    change 0+0+(n:ℝ)*(2*a*Complex.normSq (z.val.1 0)) +
      (2*c*Complex.normSq (z.val.2 0)+2*c*Complex.normSq (z.val.2 1)+(n:ℝ)*0) = b.2
    dsimp only [a]
    unfold hirzEnergy at hc
    linear_combination hc

end CannasHarness.Delzant.Ch29Hirzebruch
