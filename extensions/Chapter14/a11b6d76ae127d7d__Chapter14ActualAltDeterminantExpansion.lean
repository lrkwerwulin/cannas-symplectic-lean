import CannasHarness.Chapter14ActualComplexDeterminantWedges
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Finite basis expansion of every actual complex alternating form

This operates over the genuine complex argument space. Ordinary complex
multilinear maps are expanded in actual products of basis coordinates.
Alternatization sends those words to the pinned determinant generator and
multiplies the original alternating form by the nonzero factorial.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 280000
noncomputable section

open scoped BigOperators
open Module
namespace CannasHarness.Chapter14ActualComplexification

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ι κ : Type*} [Fintype ι]

abbrev ActualAlt (ι W : Type*) [AddCommGroup W] [Module ℂ W] := W [⋀^ι]→ₗ[ℂ] ℂ

def cxCovectorProduct (f : ι → W →ₗ[ℂ] ℂ) : MultilinearMap ℂ (fun _ : ι => W) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap f

#print axioms cxCovectorProduct

theorem cx_covector_product_apply (f : ι → W →ₗ[ℂ] ℂ) (x : ι → W) :
    cxCovectorProduct f x = ∏ i, f i (x i) := rfl

#print axioms cx_covector_product_apply

theorem cx_covector_product_eval_basis (b : Basis κ ℂ W) (u v : ι → κ)
    [Decidable (u = v)] :
    cxCovectorProduct (fun i => b.coord (u i)) (fun i => b (v i)) = if u=v then 1 else 0 := by
  classical
  by_cases h : u=v
  · subst u
    simp [cx_covector_product_apply, Basis.coord_apply]
  · rw [if_neg h, cx_covector_product_apply]
    obtain ⟨i,hi⟩ := not_forall.mp (fun h' : ∀ i, u i = v i => h (funext h'))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Basis.coord_apply, Ne.symm hi]

#print axioms cx_covector_product_eval_basis

variable [DecidableEq ι]

theorem cx_multilinear_coordinates [Fintype κ] (b : Basis κ ℂ W)
    (m : MultilinearMap ℂ (fun _ : ι => W) ℂ) :
    m = ∑ v : ι → κ, m (fun i => b (v i)) • cxCovectorProduct (fun i => b.coord (v i)) := by
  classical
  apply Module.Basis.ext_multilinear (fun _ => b)
  intro u
  simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply, cx_covector_product_eval_basis,
    smul_eq_mul]
  symm
  rw [Fintype.sum_eq_single u]
  · simp
  · intro v hv
    simp only [if_neg hv, mul_zero]

#print axioms cx_multilinear_coordinates


theorem cx_alternatization_product_is_det (f : ι → W →ₗ[ℂ] ℂ) :
    MultilinearMap.alternatization (cxCovectorProduct f) = cxDetWedge f := by
  apply AlternatingMap.ext
  intro x
  simp only [MultilinearMap.alternatization_apply, cx_det_wedge_apply, Matrix.det_apply,
    MultilinearMap.domDomCongr_apply, cx_covector_product_apply, cxCovectorMatrix]

#print axioms cx_alternatization_product_is_det

theorem cx_alternatization_commutes_smul (c : ℂ) (m : MultilinearMap ℂ (fun _ : ι => W) ℂ) :
    MultilinearMap.alternatization (c • m) = c • MultilinearMap.alternatization m := by
  apply AlternatingMap.ext
  intro x
  simp only [MultilinearMap.alternatization_apply, AlternatingMap.smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro sigma _
  exact smul_comm (Equiv.Perm.sign sigma) c _

#print axioms cx_alternatization_commutes_smul

omit [DecidableEq ι] in
theorem cx_factorial_card_ne_zero : ((Nat.factorial (Fintype.card ι)) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

#print axioms cx_factorial_card_ne_zero

theorem cx_alt_all_basis_det_expansion [Fintype κ] (b : Basis κ ℂ W) (w : ActualAlt ι W) :
    w = (↑(Nat.factorial (Fintype.card ι)) : ℂ)⁻¹ •
      ∑ v : ι → κ, w (fun i => b (v i)) • cxDetWedge (fun i => b.coord (v i)) := by
  classical
  have h := congrArg (MultilinearMap.alternatization (R := ℂ))
    (cx_multilinear_coordinates b w.toMultilinearMap)
  simp only [AlternatingMap.coe_alternatization, map_sum, cx_alternatization_commutes_smul,
    cx_alternatization_product_is_det] at h
  calc
    _ = (↑(Nat.factorial (Fintype.card ι)) : ℂ)⁻¹ •
        ((↑(Nat.factorial (Fintype.card ι)) : ℂ) • w) := by
      rw [smul_smul, inv_mul_cancel₀ (cx_factorial_card_ne_zero (ι := ι)), one_smul]
    _ = _ := by
      rw [Nat.cast_smul_eq_nsmul]
      exact congrArg (fun z : ActualAlt ι W => (↑(Nat.factorial (Fintype.card ι)) : ℂ)⁻¹ • z) h

#print axioms cx_alt_all_basis_det_expansion

omit [DecidableEq ι] in
theorem cx_alt_eq_of_basis_tuple_eval (b : Basis κ ℂ W) {u v : ActualAlt ι W}
    (h : ∀ x : ι → κ, u (fun i => b (x i)) = v (fun i => b (x i))) : u = v := by
  have he : u.toMultilinearMap = v.toMultilinearMap := Module.Basis.ext_multilinear (fun _ => b) h
  exact AlternatingMap.ext (fun x => DFunLike.congr_fun he x)


#print axioms cx_alt_eq_of_basis_tuple_eval

end CannasHarness.Chapter14ActualComplexification
