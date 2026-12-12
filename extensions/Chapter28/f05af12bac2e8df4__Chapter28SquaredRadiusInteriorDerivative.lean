import CannasHarness.Chapter28EvenAxisDerivativeData
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28SquaredRadiusInteriorDerivative
open CannasHarness.Chapter28SmoothAxisDivision
open CannasHarness.Chapter28EvenAxisDerivativeData
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (f : X × ℝ → V) (U : Set X) (hU : IsOpen U) (r : ℝ)
  (hf : ContDiffOn ℝ ∞ f (U×ˢIoo (-r) r))
  (hEven : ∀z∈U×ˢIoo (-r) r,f (axisReflect X z)=f z)
local notation "W" => U×ˢIoo (-r) r

/-- Actual substitution into the original signed-axis source. -/
def axisSquareRootCoordinate (z : X × ℝ) : X × ℝ := (z.1,Real.sqrt z.2)
local notation "sqrtC" => (axisSquareRootCoordinate : X × ℝ → X × ℝ)

def evenAxisSquareDescend : X × ℝ → V := f∘sqrtC
local notation "g" => evenAxisSquareDescend f

def evaluatedSquaredAxisDerivative : (X × ℝ) → ((X×ℝ)→L[ℝ]V) :=
  squaredAxisDerivativeModel f∘sqrtC
local notation "B" => evaluatedSquaredAxisDerivative f

omit [NormedSpace ℝ X] in
theorem axisSquareRootCoordinate_continuous : Continuous sqrtC :=
  continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd)

def squaredAxisHalfWindow : Set (X × ℝ) := U×ˢIco 0 (r^2)
def squaredAxisOpenWindow : Set (X × ℝ) := U×ˢIoo 0 (r^2)
local notation "D" => squaredAxisHalfWindow U r
local notation "O" => squaredAxisOpenWindow U r

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem squaredAxisOpenWindow_subset_half : O⊆D := Set.prod_mono_right Ioo_subset_Ico_self

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem squaredAxisHalfWindow_sqrt_mem (hr : 0<r) : MapsTo sqrtC D W := by
  intro z hz
  refine ⟨hz.1,⟨(neg_lt_zero.mpr hr).trans_le (Real.sqrt_nonneg _),?_⟩⟩
  exact (Real.sqrt_lt' hr).mpr hz.2.2

omit [CompleteSpace V] in
include hf in
theorem evenAxisSquareDescend_continuousOn (hr : 0<r) : ContinuousOn g D :=
  hf.continuousOn.comp axisSquareRootCoordinate_continuous.continuousOn
    (squaredAxisHalfWindow_sqrt_mem U r hr)

include hU hf in
theorem evaluatedSquaredAxisDerivative_continuousOn (hr : 0<r) :
    ContinuousOn B D :=
  (squaredAxisDerivativeModel_contDiffOn f U hU r hf).continuousOn.comp
    axisSquareRootCoordinate_continuous.continuousOn (squaredAxisHalfWindow_sqrt_mem U r hr)

private theorem axis_square_root_hasFDerivAt (z : X × ℝ) (hz : 0<z.2) :
    HasFDerivAt sqrtC ((ContinuousLinearMap.fst ℝ X ℝ).prod
      ((1/(2*Real.sqrt z.2))•ContinuousLinearMap.snd ℝ X ℝ)) z := by
  let S : (X×ℝ)→L[ℝ]ℝ := ContinuousLinearMap.snd ℝ X ℝ
  have hS : HasFDerivAt (fun z : X × ℝ↦Real.sqrt z.2) ((1/(2*Real.sqrt z.2))•S) z := by
    have h := ((Real.hasDerivAt_sqrt (ne_of_gt hz)).hasFDerivAt).comp z S.hasFDerivAt
    have he : (ContinuousLinearMap.toSpanSingleton ℝ (1/(2*Real.sqrt z.2))).comp S=
        (1/(2*Real.sqrt z.2))•S := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
      ring
    exact h.congr_fderiv he
  have hP : HasFDerivAt (fun z : X × ℝ↦z.1) (ContinuousLinearMap.fst ℝ X ℝ) z :=
    (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt
  exact hP.prodMk hS

include hU hf hEven in
/-- The candidate is the genuine Fréchet derivative for every
strictly positive squared radius. Actual cancellation follows the
verified real-axis factorization, never a division at zero. -/
theorem evenAxisSquareDescend_hasFDerivAt_interior (hr : 0<r) (z : X × ℝ) (hz : z∈O) :
    HasFDerivAt g (B z) z := by
  have hs := squaredAxisHalfWindow_sqrt_mem U r hr (squaredAxisOpenWindow_subset_half U r hz)
  have hD := ((hf.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  have hS := axis_square_root_hasFDerivAt z hz.2.1
  have h0 := fun x hx↦evenAxis_transverse_zero f U hU r hf hEven hr x hx
  have hfV := axisDerivativeAverage_factor (axisTransverseDerivative f) U hU r
    (axisTransverseDerivative_contDiffOn f U hU r hf) h0 (sqrtC z) hs
  have hh := hD.comp z hS
  have hCL : B z=(fderiv ℝ f (sqrtC z)).comp ((ContinuousLinearMap.fst ℝ X ℝ).prod
      ((1/(2*Real.sqrt z.2))•ContinuousLinearMap.snd ℝ X ℝ)) := by
    apply ContinuousLinearMap.ext
    intro v
    change squaredAxisDerivativeModel f (sqrtC z) v=_
    rw [ContinuousLinearMap.comp_apply,squaredAxisDerivativeModel_apply]
    change fderiv ℝ f (sqrtC z) (v.1,0)+v.2•((1/2:ℝ)•axisDerivativeAverage (axisTransverseDerivative f) (sqrtC z))=
      fderiv ℝ f (sqrtC z) (v.1,(1/(2*Real.sqrt z.2))*v.2)
    have he :
        (v.1,(1/(2*Real.sqrt z.2))*v.2)=(v.1,0)+((1/(2*Real.sqrt z.2))*v.2)•((0,1):X×ℝ) := by
      ext <;> simp [smul_eq_mul]
    rw [he,map_add,map_smul]
    have hF : fderiv ℝ f (sqrtC z) (0,1)=Real.sqrt z.2•axisDerivativeAverage (axisTransverseDerivative f) (sqrtC z) := hfV
    rw [hF,smul_smul,smul_smul]
    have hsc : v.2*(1/2:ℝ)=((1/(2*Real.sqrt z.2))*v.2)*Real.sqrt z.2 := by
      have hp : Real.sqrt z.2≠0 := (Real.sqrt_pos.mpr hz.2.1).ne'
      field_simp
    rw [hsc]
  exact hh.congr_fderiv hCL.symm
end CannasHarness.Chapter28SquaredRadiusInteriorDerivative
