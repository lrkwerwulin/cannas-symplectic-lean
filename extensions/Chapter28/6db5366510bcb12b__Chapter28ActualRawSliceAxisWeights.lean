import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualRawSliceAxisWeights

variable {I E:Type} [DecidableEq I] [AddCommGroup E] [Module ℝ E]
local notation "W" => (I→ℂ)
local notation "V" => E×W

/-- The actual native tangent vector supported on just one complex
axis of the marked native raw tube. -/
def actualRawCenterAxis (i:I) : ℂ→ₗ[ℝ]V :=
  (LinearMap.inr ℝ E W).comp (LinearMap.single ℝ (fun _ : I↦ℂ) i)

theorem actualRawCenterAxis_apply (i:I) (z:ℂ) :
    actualRawCenterAxis (E:=E) i z=(0,Pi.single i z) := rfl

def actualRawCenterSingleFlip (i:I) (v:V) : V :=
  (v.1,fun j↦if j=i then -v.2 j else v.2 j)

theorem actualRawCenterSingleFlip_axis (i:I) (z:ℂ) :
    actualRawCenterSingleFlip i (actualRawCenterAxis (E:=E) i z)=-actualRawCenterAxis i z := by
  rw [actualRawCenterAxis_apply]
  refine Prod.ext (by change (0:E)= -(0:E); rw [neg_zero]) ?_
  funext j
  change (if j=i then -(Pi.single i z : I→ℂ) j else (Pi.single i z : I→ℂ) j)= -(Pi.single i z : I→ℂ) j
  by_cases h:j=i
  · subst j
    simp
  · simp [h]

omit [AddCommGroup E] [Module ℝ E] in
theorem actualRawCenterSingleFlip_fixed (i:I) (v:V) (h:v.2 i=0) :
    actualRawCenterSingleFlip i v=v := by
  refine Prod.ext rfl (funext fun j↦?_ )
  change (if j=i then -v.2 j else v.2 j)=v.2 j
  by_cases e:j=i
  · subst j; simp [h]
  · simp [e]

/-- Actual half-turn symmetry decouples a complex axis from every
vector in the coordinate-zero hyperplane without a decomposition
of the original ambient tangent or reduction form as an input. -/
theorem actualRawCenterAxis_orthogonal
    (B:BilinForm ℝ V)
    (hB:∀i:I,∀v w:V,B (actualRawCenterSingleFlip i v) (actualRawCenterSingleFlip i w)=B v w)
    (i:I) (z:ℂ) (w:V) (hw:w.2 i=0) :
    B (actualRawCenterAxis i z) w=0 := by
  have h := hB i (actualRawCenterAxis i z) w
  rw [actualRawCenterSingleFlip_axis,actualRawCenterSingleFlip_fixed i w hw,map_neg,LinearMap.neg_apply] at h
  linarith only [h]

theorem actualRawCenterAxis_re_im (i:I) (z:ℂ) :
    actualRawCenterAxis (E:=E) i z=z.re•actualRawCenterAxis i 1+z.im•actualRawCenterAxis i Complex.I := by
  have hz : z=z.re•(1:ℂ)+z.im•Complex.I := by
    apply Complex.ext <;> simp
  exact (congrArg (actualRawCenterAxis (E:=E) i) hz).trans (by rw [map_add,map_smul,map_smul])

/-- The actual real signed area of each complex axis is nonzero,
deduced from alternating nondegeneracy and actual single-angle
half-turn symmetry. No positivity or canonical tensor premise. -/
theorem actualRawCenterAxis_area_ne_zero
    (B:BilinForm ℝ V) (hAlt:B.IsAlt) (hN:B.Nondegenerate)
    (hB:∀i:I,∀v w:V,B (actualRawCenterSingleFlip i v) (actualRawCenterSingleFlip i w)=B v w)
    (i:I) : B (actualRawCenterAxis i 1) (actualRawCenterAxis i Complex.I)≠0 := by
  intro hIm
  let a : ℂ→ₗ[ℝ]V := actualRawCenterAxis i
  have hForm (w:V) : B (a 1) w=0 := by
    let z := w.2 i
    let w₀ := w-a z
    have hw₀ : w₀.2 i=0 := by
      change w.2 i-(a z).2 i=0
      simp [a,actualRawCenterAxis_apply,z]
    have hAz : B (a 1) (a z)=0 := by
      have hR : a z=z.re•a 1+z.im•a Complex.I := actualRawCenterAxis_re_im i z
      rw [hR,map_add,map_smul,map_smul]
      change z.re*B (a 1) (a 1)+z.im*B (a 1) (a Complex.I)=0
      rw [hAlt (a 1),hIm,mul_zero,mul_zero,add_zero]
    calc
      B (a 1) w=B (a 1) (w₀+a z) := congrArg _ (sub_add_cancel w (a z)).symm
      _=B (a 1) w₀+B (a 1) (a z) := map_add (B (a 1)) _ _
      _=0 := by rw [actualRawCenterAxis_orthogonal B hB i 1 w₀ hw₀,hAz,zero_add]
  have h := congrArg (fun v:V↦v.2 i) (hN.1 (a 1) hForm)
  change (a 1).2 i=0 at h
  simp [a,actualRawCenterAxis_apply] at h

/-- The choice of complex orientation needed for a positive raw
slice is derived axis by axis. Only the corresponding orientation
branch is selected; this does not assert the lattice/chart change. -/
theorem actualRawCenterAxis_positive_orientation
    (B:BilinForm ℝ V) (hAlt:B.IsAlt) (hN:B.Nondegenerate)
    (hB:∀i:I,∀v w:V,B (actualRawCenterSingleFlip i v) (actualRawCenterSingleFlip i w)=B v w) :
    ∃ s:I→Bool,∀i:I,0<B (actualRawCenterAxis i 1)
      (actualRawCenterAxis i (if s i then -Complex.I else Complex.I)) := by
  classical
  let e (i:I) := B (actualRawCenterAxis i 1) (actualRawCenterAxis i Complex.I)
  refine ⟨fun i↦decide (e i<0),fun i↦?_⟩
  have h := actualRawCenterAxis_area_ne_zero B hAlt hN hB i
  by_cases hi:e i<0
  · simp only [decide_eq_true_eq,hi,if_true,map_neg]
    exact neg_pos.mpr hi
  · simp only [decide_eq_true_eq,hi,if_false]
    exact lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm h)

#print axioms actualRawCenterAxis_orthogonal
#print axioms actualRawCenterAxis_area_ne_zero
#print axioms actualRawCenterAxis_positive_orientation
end CannasHarness.Chapter28ActualRawSliceAxisWeights
