import CannasHarness.HW20ActualRowGrassmannIntrinsicJForm
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! A real metric on the same original quotient tangents, using the
negative of the original signed tensor and the intrinsic column J.
No other Grassmannian or pre-existing metric is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

noncomputable section
open Function
open scoped Matrix Matrix.Norms.Elementwise Manifold

namespace CannasHarness.Smooth.HW20ActualRowGrassmannSignedMetric

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJForm

/-- The literal two-slot evaluation as a continuous linear map with
values in continuous real bilinear forms. -/
def nativeTwoSlotCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  let S := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
  (ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) (E →L[ℝ] ℝ)
    S.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ)
      (n := 1)).toContinuousLinearMap

theorem nativeTwoSlotCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    nativeTwoSlotCLM E a u v = a ![u,v] := by
  change a.curryLeft u (fun _ : Fin 1 ↦ v) = _
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Compose the second slot with the actual J. The input a is the
unchanged original form; the minus sign is explicit. -/
def nativeNegativeFormMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (J : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((nativeTwoSlotCLM E (-a)).flip.comp J).flip

theorem nativeNegativeFormMetric_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (J : E →L[ℝ] E) (u v : E) :
    nativeNegativeFormMetric a J u v = -a ![u,J v] :=
  nativeTwoSlotCLM_apply (-a) u (J v)

private theorem nativeTwoSlot_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    a ![v,u] = -a ![u,v] := by
  have h := a.toAlternatingMap.map_swap (![u,v] : Fin 2 → E)
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have hTuple : (![u,v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v,u] := by
    funext i
    fin_cases i
    · exact congrArg (![u,v] : Fin 2 → E) (Equiv.swap_apply_left (0 : Fin 2) (1 : Fin 2))
    · exact congrArg (![u,v] : Fin 2 → E) (Equiv.swap_apply_right (0 : Fin 2) (1 : Fin 2))
  rw [hTuple] at h
  exact h

private theorem nativeTwoSlot_neg_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    a ![u,-v] = -a ![u,v] := by
  simpa only [nativeTwoSlotCLM_apply] using map_neg (nativeTwoSlotCLM E a u) v

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ

/-- The actual compatible metric g = (-ω)(-,J-) on the original
real tangent type, not a metric on a model transported by fiat. -/
def actualRowIntrinsicSignedMetric (q : Q) : W →L[ℝ] W →L[ℝ] ℝ :=
  nativeNegativeFormMetric (actualRowQuotientPointwiseTwoForm q) (actualRowIntrinsicJ q)

theorem actualRowIntrinsicSignedMetric_eval (q : Q) (u v : W) :
    actualRowIntrinsicSignedMetric q u v =
      -actualRowQuotientPointwiseTwoForm q ![u,actualRowIntrinsicJ q v] :=
  nativeNegativeFormMetric_apply _ _ _ _

theorem actualRowIntrinsicSignedMetric_symmetric (q : Q) (u v : W) :
    actualRowIntrinsicSignedMetric q u v = actualRowIntrinsicSignedMetric q v u := by
  let a := actualRowQuotientPointwiseTwoForm q
  let J := actualRowIntrinsicJ q
  have h : a ![J u,v] = -a ![u,J v] := by
    have h₀ := actualRowQuotientForm_intrinsicJ_invariant q u (J v)
    change a ![J u,J (J v)] = a ![u,J v] at h₀
    have hSq : J (J v) = -v := actualRowIntrinsicJ_sq q v
    rw [hSq,nativeTwoSlot_neg_right] at h₀
    linarith
  rw [actualRowIntrinsicSignedMetric_eval,actualRowIntrinsicSignedMetric_eval]
  change -a ![u,J v] = -a ![v,J u]
  rw [nativeTwoSlot_swap a (J u) v,h,neg_neg]

theorem actualRowIntrinsicSignedMetric_pos (q : Q) (u : W) (hu : u ≠ 0) :
    0 < actualRowIntrinsicSignedMetric q u u := by
  rw [actualRowIntrinsicSignedMetric_eval]
  exact actualRowQuotientNegForm_intrinsicJ_phase_pos q u hu

theorem actualRowIntrinsicSignedMetric_J_orthogonal (q : Q) (u v : W) :
    actualRowIntrinsicSignedMetric q (actualRowIntrinsicJ q u) (actualRowIntrinsicJ q v) =
      actualRowIntrinsicSignedMetric q u v := by
  calc
    _ = -actualRowQuotientPointwiseTwoForm q
        ![actualRowIntrinsicJ q u,actualRowIntrinsicJ q (actualRowIntrinsicJ q v)] :=
      actualRowIntrinsicSignedMetric_eval _ _ _
    _ = -actualRowQuotientPointwiseTwoForm q ![u,actualRowIntrinsicJ q v] :=
      congrArg Neg.neg (actualRowQuotientForm_intrinsicJ_invariant q u (actualRowIntrinsicJ q v))
    _ = _ := (actualRowIntrinsicSignedMetric_eval q u v).symm

/-- Fundamental convention β(u,v)=g(Ju,v), hence β is exactly -ω;
no positivity assertion for the unchanged original signed ω. -/
theorem actualRowIntrinsicSignedMetric_fundamental (q : Q) (u v : W) :
    actualRowIntrinsicSignedMetric q (actualRowIntrinsicJ q u) v =
      (-actualRowQuotientPointwiseTwoForm q) ![u,v] := by
  calc
    _ = -actualRowQuotientPointwiseTwoForm q ![actualRowIntrinsicJ q u,actualRowIntrinsicJ q v] :=
      actualRowIntrinsicSignedMetric_eval _ _ _
    _ = _ := congrArg Neg.neg (actualRowQuotientForm_intrinsicJ_invariant q u v)

#print axioms nativeTwoSlotCLM_apply
#print axioms nativeNegativeFormMetric_apply
#print axioms actualRowIntrinsicSignedMetric_eval
#print axioms actualRowIntrinsicSignedMetric_symmetric
#print axioms actualRowIntrinsicSignedMetric_pos
#print axioms actualRowIntrinsicSignedMetric_J_orthogonal
#print axioms actualRowIntrinsicSignedMetric_fundamental
end CannasHarness.Smooth.HW20ActualRowGrassmannSignedMetric
