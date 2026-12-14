import CannasHarness.Chapter14ActualAltDeterminantExpansion
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Finite coefficients of the actual complex alternating fibre

The same genuine complex alternating map is encoded by evaluations on the
words of a fixed finite complex basis. The saved determinant formula is a
linear decoder on all tables and is a left inverse on actual forms. For
any fixed complex linear operator on these forms, its output evaluation
is a finite, constant linear combination of the input coefficients.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section

open Module
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {κ : Type*} {k : ℕ}

def cxActualAltCoeff (b : Basis κ ℂ V) :
    ActualAlt (Fin k) V →ₗ[ℂ] ((Fin k → κ) → ℂ) where
  toFun w u := w (fun i => b (u i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cx_actual_alt_coeff_apply (b : Basis κ ℂ V) (w : ActualAlt (Fin k) V)
    (u : Fin k → κ) :
    cxActualAltCoeff b w u = w (fun i => b (u i)) := rfl

theorem cx_actual_alt_coeff_injective (b : Basis κ ℂ V) :
    Function.Injective (cxActualAltCoeff (k := k) b) := by
  intro u v h
  exact cx_alt_eq_of_basis_tuple_eval b (fun i => congrFun h i)

variable [Fintype κ]

def cxActualAltDecode (b : Basis κ ℂ V) :
    ((Fin k → κ) → ℂ) →ₗ[ℂ] ActualAlt (Fin k) V :=
  ((Nat.factorial (Fintype.card (Fin k)) : ℂ)⁻¹) •
    ∑ u : Fin k → κ,
      (LinearMap.proj u : ((Fin k → κ) → ℂ) →ₗ[ℂ] ℂ).smulRight
        (cxDetWedge (fun i => b.coord (u i)))

theorem cx_actual_alt_decode_apply (b : Basis κ ℂ V) (c : (Fin k → κ) → ℂ) :
    cxActualAltDecode b c = ((Nat.factorial (Fintype.card (Fin k)) : ℂ)⁻¹) •
      ∑ u : Fin k → κ, c u • cxDetWedge (fun i => b.coord (u i)) := by
  simp [cxActualAltDecode, LinearMap.sum_apply]

theorem cx_actual_alt_decode_left_inverse (b : Basis κ ℂ V) :
    Function.LeftInverse (cxActualAltDecode (k := k) b) (cxActualAltCoeff b) := by
  intro w
  rw [cx_actual_alt_decode_apply]
  exact (cx_alt_all_basis_det_expansion b w).symm

theorem cx_actual_alt_coeff_matrix_eval (b : Basis κ ℂ V)
    (P : ActualAlt (Fin k) V →ₗ[ℂ] ActualAlt (Fin k) V)
    (w : ActualAlt (Fin k) V) (v : Fin k → V) :
    P w v = ∑ u : Fin k → κ,
      (((Nat.factorial (Fintype.card (Fin k)) : ℂ)⁻¹) *
          P (cxDetWedge (fun i => b.coord (u i))) v) *
        cxActualAltCoeff b w u := by
  let ev := cxAltEvalLinear v
  change ev (P w) = ∑ u : Fin k → κ,
    (((Nat.factorial (Fintype.card (Fin k)) : ℂ)⁻¹) *
        ev (P (cxDetWedge (fun i => b.coord (u i))))) * cxActualAltCoeff b w u
  conv_lhs => rw [← cx_actual_alt_decode_left_inverse b w]
  rw [cx_actual_alt_decode_apply]
  simp only [map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

end Algebra

section Smooth
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {κ : Type*} [Fintype κ] {k : ℕ}
    {s : Set X} {n : ℕ∞ω}

theorem cx_actual_alt_constant_operator_smooth_eval (b : Basis κ ℂ V)
    (P : ActualAlt (Fin k) V →ₗ[ℂ] ActualAlt (Fin k) V) (w : X → ActualAlt (Fin k) V)
    (hw : ∀ u : Fin k → κ, ContDiffOn ℝ n (fun y => cxActualAltCoeff b (w y) u) s)
    (v : Fin k → V) :
    ContDiffOn ℝ n (fun y => P (w y) v) s := by
  let a (u : Fin k → κ) :=
    ((Nat.factorial (Fintype.card (Fin k)) : ℂ)⁻¹) *
      P (cxDetWedge (fun i => b.coord (u i))) v
  have h : ContDiffOn ℝ n (fun y => ∑ u : Fin k → κ, a u * cxActualAltCoeff b (w y) u) s :=
    ContDiffOn.sum (fun u _ => by simpa only [smul_eq_mul] using (hw u).const_smul (a u))
  exact h.congr (fun y _ => cx_actual_alt_coeff_matrix_eval b P (w y) v)

theorem cx_actual_alt_coeff_smooth_equiv (b : Basis κ ℂ V) (w : X → ActualAlt (Fin k) V) :
    ContDiffOn ℝ n (fun y => cxActualAltCoeff b (w y)) s ↔
      ∀ v : Fin k → V, ContDiffOn ℝ n (fun y => w y v) s := by
  constructor
  · intro h v
    exact cx_actual_alt_constant_operator_smooth_eval b LinearMap.id w (contDiffOn_pi.mp h) v
  · intro h
    exact contDiffOn_pi.mpr (fun u => h (fun i => b (u i)))

theorem cx_actual_alt_basis_change_coefficient_smooth {κ₂ : Type*} [Fintype κ₂]
    (b : Basis κ ℂ V) (c : Basis κ₂ ℂ V) (w : X → ActualAlt (Fin k) V) :
    ContDiffOn ℝ n (fun y => cxActualAltCoeff b (w y)) s ↔
      ContDiffOn ℝ n (fun y => cxActualAltCoeff c (w y)) s :=
  (cx_actual_alt_coeff_smooth_equiv b w).trans (cx_actual_alt_coeff_smooth_equiv c w).symm

end Smooth

#print axioms cxActualAltCoeff
#print axioms cx_actual_alt_coeff_injective
#print axioms cxActualAltDecode
#print axioms cx_actual_alt_decode_apply
#print axioms cx_actual_alt_decode_left_inverse
#print axioms cx_actual_alt_coeff_matrix_eval
#print axioms cx_actual_alt_constant_operator_smooth_eval
#print axioms cx_actual_alt_coeff_smooth_equiv
#print axioms cx_actual_alt_basis_change_coefficient_smooth

end CannasHarness.Chapter14ActualComplexification
