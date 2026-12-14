import CannasHarness.Chapter14ActualComplexAltDerivativeSlot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Literal signed coordinate alternation on the actual complexified fibre

Take the actual derivative covector of each genuine table entry and insert
it as the first column of its determinant. The Laplace expansion is exactly
the alternating sum over the omitted argument. No inter-chart exterior
naturality is asserted here.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1070000
noncomputable section

open Module
open scoped ContDiff BigOperators TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section Cofactor
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}

theorem cx_det_wedge_first_covector_signed_sum (α : V →ₗ[ℂ] ℂ)
    (β : Fin k → V →ₗ[ℂ] ℂ) (v : Fin (k+1) → V) :
    cxDetWedge (Fin.cons α β) v = ∑ i : Fin (k+1), (-1 : ℂ)^i.val *
      α (v i) * cxDetWedge β (fun j => v (i.succAbove j)) := by
  rw [cx_det_wedge_apply, Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  have hz : cxCovectorMatrix (Fin.cons α β) v i 0 = α (v i) := by
    simp [cxCovectorMatrix]
  have hsub : (cxCovectorMatrix (Fin.cons α β) v).submatrix i.succAbove Fin.succ =
      cxCovectorMatrix β (fun j => v (i.succAbove j)) := by
    ext j l
    change ((Fin.cons α β : Fin (k+1) → V →ₗ[ℂ] ℂ) l.succ) (v (i.succAbove j)) =
      β l (v (i.succAbove j))
    rw [Fin.cons_succ]
  rw [hz, hsub, cx_det_wedge_apply]

end Cofactor

section Exterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} [Fintype κ] {k : ℕ}

def cxActualLocalSignedExterior (b : Basis κ ℂ (Cx E))
    (w : E → ActualAlt (Fin k) (Cx E)) (x : E) :
    ActualAlt (Fin (k+1)) (Cx E) :=
  ((Nat.factorial (Fintype.card (Fin k)) : ℂ)⁻¹) •
    ∑ u : Fin k → κ,
      cxDetWedge (Fin.cons ((LinearMap.proj u).comp (cxActualComplexAltTableD b w x))
        (fun i => b.coord (u i)))

theorem cx_actual_local_signed_exterior_eval (b : Basis κ ℂ (Cx E))
    (w : E → ActualAlt (Fin k) (Cx E)) (x : E) (v : Fin (k+1) → Cx E) :
    cxActualLocalSignedExterior b w x v =
      ∑ i : Fin (k+1), (-1 : ℂ)^i.val *
        cxActualComplexAltSlotD b w x (v i) (fun j => v (i.succAbove j)) := by
  let d := cxActualComplexAltTableD b w x
  let m : ℂ := (Nat.factorial (Fintype.card (Fin k)) : ℂ)⁻¹
  let σ (i : Fin (k+1)) : ℂ := (-1 : ℂ)^i.val
  let W (u : Fin k → κ) (i : Fin (k+1)) := cxDetWedge (fun j => b.coord (u j))
    (fun j => v (i.succAbove j))
  let ev := cxAltEvalLinear v
  calc
    cxActualLocalSignedExterior b w x v =
      m * ∑ u : Fin k → κ, ∑ i : Fin (k+1), σ i * d (v i) u * W u i := by
        change ev (m • ∑ u : Fin k → κ,
          cxDetWedge (Fin.cons ((LinearMap.proj u).comp d) (fun i => b.coord (u i)))) = _
        rw [map_smul, map_sum, smul_eq_mul]
        apply congrArg (fun z : ℂ => m * z)
        apply Finset.sum_congr rfl
        intro u _
        exact cx_det_wedge_first_covector_signed_sum ((LinearMap.proj u).comp d)
          (fun i => b.coord (u i)) v
    _ = m * ∑ i : Fin (k+1), ∑ u : Fin k → κ, σ i * d (v i) u * W u i := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (k+1), σ i * (m * ∑ u : Fin k → κ, d (v i) u * W u i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (∑ u : Fin k → κ, σ i * d (v i) u * W u i) =
          σ i * ∑ u : Fin k → κ, d (v i) u * W u i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        exact mul_assoc _ _ _
      rw [hi]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun c : ℂ => σ i * c)
      exact (cx_actual_alt_decode_eval b (d (v i)) (fun j => v (i.succAbove j))).symm

theorem cx_actual_local_signed_exterior_on_real_lifts (b : Basis κ ℂ (Cx E))
    (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x) (v : Fin (k+1) → E) :
    cxActualLocalSignedExterior b w x (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) =
      ∑ i : Fin (k+1), (-1 : ℂ)^i.val *
        fderiv ℝ (fun y => w y (fun j => (1 : ℂ) ⊗ₜ[ℝ] v (i.succAbove j))) x (v i) := by
  rw [cx_actual_local_signed_exterior_eval]
  apply Finset.sum_congr rfl
  intro i _
  rw [cx_actual_complex_alt_slot_D_eval_real_lift b w x hx]

theorem cx_actual_local_signed_exterior_basis_independent {κ' : Type*} [Fintype κ']
    (b : Basis κ ℂ (Cx E)) (b' : Basis κ' ℂ (Cx E))
    (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (hx' : DifferentiableAt ℝ (fun y => cxActualAltCoeff b' (w y)) x) :
    cxActualLocalSignedExterior b w x = cxActualLocalSignedExterior b' w x := by
  apply AlternatingMap.ext
  intro v
  rw [cx_actual_local_signed_exterior_eval, cx_actual_local_signed_exterior_eval,
    cx_actual_complex_alt_slot_D_basis_independent b b' w x hx hx']

end Exterior

#print axioms cx_det_wedge_first_covector_signed_sum
#print axioms cxActualLocalSignedExterior
#print axioms cx_actual_local_signed_exterior_eval
#print axioms cx_actual_local_signed_exterior_on_real_lifts
#print axioms cx_actual_local_signed_exterior_basis_independent

end CannasHarness.Chapter14ActualComplexification
