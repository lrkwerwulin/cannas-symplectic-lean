import CannasHarness.Chapter14ActualComplexAltCoefficientCodec
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Derivative of the actual finite alternating coefficient table

The encoder/decoder composite fixes the actual table for every input.
Differentiating that fixed-point relation proves that the real derivative
satisfies the same true coefficient constraints, not merely a formal
array relation. A fixed evaluation of the reconstructed derivative is
the real Fréchet derivative of the actual scalar evaluation.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 840000
noncomputable section

open Module
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Reconstruct
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_alt_decode_eval (b : Basis κ ℂ V) (c : (Fin k → κ) → ℂ)
    (v : Fin k → V) :
    cxActualAltDecode b c v = ((Nat.factorial (Fintype.card (Fin k)) : ℂ)⁻¹) *
      ∑ u : Fin k → κ, c u * cxDetWedge (fun i => b.coord (u i)) v := by
  let L := cxAltEvalLinear v
  change L (cxActualAltDecode b c) = _
  rw [cx_actual_alt_decode_apply]
  simp only [map_smul, map_sum, smul_eq_mul]
  rfl

def cxActualAltTableProjection (b : Basis κ ℂ V) :
    ((Fin k → κ) → ℂ) →ₗ[ℂ] ((Fin k → κ) → ℂ) :=
  (cxActualAltCoeff b).comp (cxActualAltDecode b)

theorem cx_actual_alt_table_projection_fix (b : Basis κ ℂ V) (w : ActualAlt (Fin k) V) :
    cxActualAltTableProjection b (cxActualAltCoeff b w) = cxActualAltCoeff b w := by
  change cxActualAltCoeff b (cxActualAltDecode b (cxActualAltCoeff b w)) = _
  rw [cx_actual_alt_decode_left_inverse]

end Reconstruct

section Diff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {κ : Type*} [Fintype κ] {k : ℕ}

abbrev cxActualAltTableDerivative (b : Basis κ ℂ V) (w : X → ActualAlt (Fin k) V)
    (x : X) : X →L[ℝ] ((Fin k → κ) → ℂ) :=
  fderiv ℝ (fun y => cxActualAltCoeff b (w y)) x

theorem cx_actual_alt_derivative_table_valid (b : Basis κ ℂ V) (w : X → ActualAlt (Fin k) V)
    (x : X) (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x) (v : X) :
    cxActualAltCoeff b (cxActualAltDecode b (cxActualAltTableDerivative b w x v)) =
      cxActualAltTableDerivative b w x v := by
  let F := fun y => cxActualAltCoeff b (w y)
  let P := (cxActualAltTableProjection (k := k) b).toContinuousLinearMap.restrictScalars ℝ
  have hEq : (P : ((Fin k → κ) → ℂ) → ((Fin k → κ) → ℂ)) ∘ F = F :=
    funext (fun y => cx_actual_alt_table_projection_fix b (w y))
  have hp : HasFDerivAt ((P : ((Fin k → κ) → ℂ) → ((Fin k → κ) → ℂ)) ∘ F)
      (P.comp (fderiv ℝ F x)) x :=
    P.hasFDerivAt.comp x hx.hasFDerivAt
  rw [hEq] at hp
  exact (DFunLike.congr_fun hp.fderiv v).symm

theorem cx_actual_alt_derivative_eval (b : Basis κ ℂ V) (w : X → ActualAlt (Fin k) V)
    (x : X) (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (v : X) (q : Fin k → V) :
    cxActualAltDecode b (cxActualAltTableDerivative b w x v) q =
      fderiv ℝ (fun y => w y q) x v := by
  let F := fun y => cxActualAltCoeff b (w y)
  let P := ((cxAltEvalLinear q).comp (cxActualAltDecode b)).toContinuousLinearMap.restrictScalars ℝ
  have hEq : (P : ((Fin k → κ) → ℂ) → ℂ) ∘ F = fun y => w y q := by
    funext y
    change cxActualAltDecode b (cxActualAltCoeff b (w y)) q = w y q
    rw [cx_actual_alt_decode_left_inverse]
  have hp : HasFDerivAt ((P : ((Fin k → κ) → ℂ) → ℂ) ∘ F)
      (P.comp (fderiv ℝ F x)) x :=
    P.hasFDerivAt.comp x hx.hasFDerivAt
  rw [hEq] at hp
  exact (DFunLike.congr_fun hp.fderiv v).symm

end Diff

#print axioms cx_actual_alt_decode_eval
#print axioms cxActualAltTableProjection
#print axioms cx_actual_alt_table_projection_fix
#print axioms cxActualAltTableDerivative
#print axioms cx_actual_alt_derivative_table_valid
#print axioms cx_actual_alt_derivative_eval

end CannasHarness.Chapter14ActualComplexification
