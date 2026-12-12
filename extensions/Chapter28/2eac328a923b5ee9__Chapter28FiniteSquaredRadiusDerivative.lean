import CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28FiniteSquaredRadiusDerivative
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Chapter28FiniteRadiusAxisDivision
open CannasHarness.Chapter28FiniteRadiusAxisParity
open CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Y" => RadiusProduct ι X

/-- Actual coordinatewise positive square-root differential. Do not
use this expression at a wall to derive a differentiability claim. -/
def boxSqrtPositiveDerivative (z : Y) : Y →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ X (ι→ℝ)).prod
    (ContinuousLinearMap.pi fun i ↦ (1/(2*Real.sqrt (z.2 i))) • boxAxisEval X i)

omit [Fintype ι] [DecidableEq ι] in
theorem boxSqrtPositiveDerivative_apply (z v : Y) :
    boxSqrtPositiveDerivative z v=(v.1,fun i ↦ (1/(2*Real.sqrt (z.2 i)))*v.2 i) := rfl

omit [DecidableEq ι] in
theorem finiteSignedSqrt_hasFDerivAt_positive (z : Y) (hz : ∀i,0<z.2 i) :
    HasFDerivAt finiteSignedSqrt (boxSqrtPositiveDerivative z) z := by
  have h1 : HasFDerivAt (fun z : Y ↦ z.1) (ContinuousLinearMap.fst ℝ X (ι→ℝ)) z :=
    (ContinuousLinearMap.fst ℝ X (ι→ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : Y ↦ fun i : ι ↦ Real.sqrt (z.2 i))
      (ContinuousLinearMap.pi fun i ↦ (1/(2*Real.sqrt (z.2 i))) • boxAxisEval X i) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    let L := boxAxisEval X i
    let a : ℝ := 1/(2*Real.sqrt (z.2 i))
    have h := ((Real.hasDerivAt_sqrt (hz i).ne').hasFDerivAt).comp z L.hasFDerivAt
    have he : (ContinuousLinearMap.toSpanSingleton ℝ a).comp L=a•L := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply,smul_eq_mul]
      ring
    exact h.congr_fderiv he
  exact h1.prodMk h2

def finiteBoxSqrtDescend (f : Y→V) : Y→V := fun z ↦ f (finiteSignedSqrt z)

def finiteBoxDescentDerivative (f : Y→V) (z : Y) : Y→L[ℝ] V :=
  finiteBoxDerivativeModel f (finiteSignedSqrt z)

variable (f : RadiusProduct ι X → V) (U : Set X) (hU : IsOpen U) (r : ℝ)
  (hf : ContDiffOn ℝ ∞ f (finiteSignedRadiusBox (ι:=ι) U r))
  (hEven : ∀(j : ι) (z : RadiusProduct ι X), z∈finiteSignedRadiusBox U r →
    f (radiusBoxFlip X j z)=f z)
local notation "W" => finiteSignedRadiusBox (ι:=ι) U r
local notation "O" => finiteOpenSquaredRadiusBox (ι:=ι) U r
local notation "D" => finiteHalfSquaredRadiusBox (ι:=ι) U r

omit [DecidableEq ι] [CompleteSpace V] in
include hf in
theorem finiteBoxSqrtDescend_continuousOn (hr : 0<r) :
    ContinuousOn (finiteBoxSqrtDescend f) D :=
  hf.continuousOn.comp finiteSignedSqrt_continuous.continuousOn (finiteSignedSqrt_mapsTo U r hr)

include hU hf in
theorem finiteBoxDescentDerivative_continuousOn (hr : 0<r) :
    ContinuousOn (finiteBoxDescentDerivative f) D :=
  (finiteBoxDerivativeModel_contDiffOn f U hU r hf).continuousOn.comp
    finiteSignedSqrt_continuous.continuousOn (finiteSignedSqrt_mapsTo U r hr)

include hU hf hEven in
/-- Exact native differential on the positive interior. Each canceled
square-root denominator is paired with its own actual radius factor. -/
theorem finiteBoxSqrtDescend_hasFDerivAt_interior (hr : 0<r) (z : Y) (hz : z∈O) :
    HasFDerivAt (finiteBoxSqrtDescend f) (finiteBoxDescentDerivative f z) z := by
  let y := finiteSignedSqrt z
  have hy : y∈W := finiteSignedSqrt_mapsTo U r hr (finiteOpenSquaredRadiusBox_subset_half U r hz)
  have hs : ∀ i,0<z.2 i := fun i ↦ (hz.2 i (mem_univ i)).1
  have hSq := finiteSignedSqrt_hasFDerivAt_positive z hs
  have hF := ((hf.contDiffAt ((finiteSignedRadiusBox_isOpen (ι:=ι) U hU r).mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h := hF.comp z hSq
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ f y (boxSqrtPositiveDerivative z v)=finiteBoxDerivativeModel f y v
  rw [finiteBoxDerivativeModel_apply]
  let w := boxSqrtPositiveDerivative z v
  have h1 : w.1=v.1 := rfl
  have h2 (i : ι) : w.2 i=(1/(2*Real.sqrt (z.2 i)))*v.2 i := rfl
  change fderiv ℝ f y w=_
  nth_rw 1 [radiusBox_decompose w]
  rw [map_add,map_sum,h1]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hT := boxAxisDerivative_contDiffOn f U hU r hf i
  have hP := boxAxisDerivative_parity_of_even f U hU r hf hEven i
  have hzT := parity_axis_eq_zero (boxAxisDerivative f i) U r i hP
  have hDiv := finiteAxisAverage_factor (boxAxisDerivative f i) U hU r hT i hzT y hy
  rw [map_smul,h2]
  change ((1/(2*Real.sqrt (z.2 i)))*v.2 i) • (boxAxisDerivative f i y)=_
  rw [hDiv,smul_smul,smul_smul]
  have he : ((1/(2*Real.sqrt (z.2 i)))*v.2 i)*y.2 i=v.2 i*(1/2:ℝ) := by
    change ((1/(2*Real.sqrt (z.2 i)))*v.2 i)*Real.sqrt (z.2 i)=v.2 i*(1/2:ℝ)
    have hq : Real.sqrt (z.2 i)≠0 := (Real.sqrt_pos.mpr (hs i)).ne'
    field_simp
  rw [he]

include hU hf hEven in
/-- True simultaneous within derivative on the original whole finite
sector. No individual boundary coordinate is divided by. -/
theorem finiteBoxSqrtDescend_hasFDerivWithinAt (hr : 0<r) (z : Y) (hz : z∈D) :
    HasFDerivWithinAt (finiteBoxSqrtDescend f) (finiteBoxDescentDerivative f z) D z :=
  finiteSquaredBox_hasFDerivWithinAt U hU r (finiteBoxSqrtDescend f) (finiteBoxDescentDerivative f)
    (finiteBoxSqrtDescend_continuousOn f U r hf hr)
    (finiteBoxDescentDerivative_continuousOn f U hU r hf hr)
    (finiteBoxSqrtDescend_hasFDerivAt_interior f U hU r hf hEven hr) z hz
end CannasHarness.Chapter28FiniteSquaredRadiusDerivative
