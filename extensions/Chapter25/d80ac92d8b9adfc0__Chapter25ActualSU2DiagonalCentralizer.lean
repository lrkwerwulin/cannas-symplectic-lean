import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Circle

/-! The standard maximal torus in actual matrix SU(2), and the full
centralizer of one of its noncentral elements. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open ComplexConjugate
namespace CannasHarness.Smooth.Ch25SU2

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev SU2 := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)

def phaseDiagonalEntries (z : Circle) : Fin 2 → ℂ :=
  ![(z : ℂ),((z⁻¹ : Circle) : ℂ)]

def phaseDiagonal (z : Circle) : Matrix2 :=
  Matrix.diagonal (phaseDiagonalEntries z)

private theorem circle_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def,← Circle.coe_inv_eq_conj,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]

theorem phaseDiagonal_native_MEM (z : Circle) :
    phaseDiagonal z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_,?_⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    rw [phaseDiagonal,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i
    · exact circle_mul_star z
    · exact circle_mul_star z⁻¹
  · rw [phaseDiagonal,Matrix.det_diagonal,Fin.prod_univ_two]
    change (z : ℂ) * ((z⁻¹ : Circle) : ℂ) = 1
    rw [← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]

def stockCircleTorus : Circle →* SU2 where
  toFun z := ⟨phaseDiagonal z,phaseDiagonal_native_MEM z⟩
  map_one' := Subtype.ext (by
    change Matrix.diagonal (phaseDiagonalEntries 1) = 1
    rw [← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i <;> simp [phaseDiagonalEntries])
  map_mul' z w := Subtype.ext (by
    change Matrix.diagonal (phaseDiagonalEntries (z*w)) =
      Matrix.diagonal (phaseDiagonalEntries z) * Matrix.diagonal (phaseDiagonalEntries w)
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i
    · exact Circle.coe_mul z w
    · change (((z*w)⁻¹ : Circle) : ℂ) = ((z⁻¹ : Circle) : ℂ)*((w⁻¹ : Circle) : ℂ)
      rw [mul_inv_rev,Circle.coe_mul,mul_comm])

theorem stockCircleTorus_injective : Function.Injective stockCircleTorus := by
  intro z w h
  apply Circle.coe_injective
  have hh := congrArg (fun a : SU2 => a.val 0 0) h
  simpa [stockCircleTorus,phaseDiagonal,phaseDiagonalEntries] using hh

private theorem distinctDiagonal (z : Circle) (hz : z^2 ≠ 1) :
    (z : ℂ) ≠ ((z⁻¹ : Circle) : ℂ) := by
  intro h
  have hh : z = z⁻¹ := Circle.coe_injective h
  apply hz
  calc
    z^2 = z*z := pow_two _
    _ = z*z⁻¹ := congrArg (fun w : Circle => z*w) hh
    _ = 1 := mul_inv_cancel _

theorem stockCircleTorus_commute (z w : Circle) : Commute (stockCircleTorus z) (stockCircleTorus w) :=
  show stockCircleTorus z * stockCircleTorus w = stockCircleTorus w * stockCircleTorus z from
    ((map_mul stockCircleTorus z w).symm.trans
      ((congrArg stockCircleTorus (mul_comm z w)).trans (map_mul stockCircleTorus w z)))

private theorem circle_mem_of_normSq (a : ℂ) (h : Complex.normSq a = 1) :
    a ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Complex.normSq_eq_norm_sq] at h
  rw [Metric.mem_sphere,dist_zero_right]
  rcases sq_eq_one_iff.mp h with ha | ha
  · exact ha
  · linarith [norm_nonneg a]

theorem stockSU2_diag_centralizer (z : Circle) (hz : z^2 ≠ 1) (U : SU2) :
    Commute U (stockCircleTorus z) ↔ ∃ w : Circle, U = stockCircleTorus w := by
  constructor
  · intro h
    have hmat : U.val * phaseDiagonal z = phaseDiagonal z * U.val := congrArg Subtype.val h.eq
    have h₀₁ : U.val 0 1 * ((z⁻¹ : Circle) : ℂ) = (z : ℂ)*U.val 0 1 := by
      have h₀₁ := congrArg (fun a : Matrix2 => a 0 1) hmat
      simpa only [phaseDiagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,phaseDiagonalEntries,
        Matrix.cons_val_zero,Matrix.cons_val_one] using h₀₁
    have h₁₀ : U.val 1 0 * (z : ℂ) = ((z⁻¹ : Circle) : ℂ)*U.val 1 0 := by
      have h₁₀ := congrArg (fun a : Matrix2 => a 1 0) hmat
      simpa only [phaseDiagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,phaseDiagonalEntries,
        Matrix.cons_val_zero,Matrix.cons_val_one] using h₁₀
    have hn := distinctDiagonal z hz
    have c₀₁ : U.val 0 1 = 0 := by
      have h' : U.val 0 1 * (((z⁻¹ : Circle) : ℂ)-(z : ℂ)) = 0 := by
        linear_combination h₀₁
      exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hn.symm)
    have c₁₀ : U.val 1 0 = 0 := by
      have h' : U.val 1 0 * ((z : ℂ)-((z⁻¹ : Circle) : ℂ)) = 0 := by
        linear_combination h₁₀
      exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hn)
    have hu : U.val * star U.val = 1 := Matrix.mem_unitaryGroup_iff.mp U.property.1
    have ha : Complex.normSq (U.val 0 0) = 1 := by
      have he := congrArg (fun a : Matrix2 => a 0 0) hu
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply,Complex.star_def,c₀₁,
        Matrix.one_apply_eq,Complex.mul_conj] at he
      have ht : Complex.normSq (U.val 0 0) + Complex.normSq 0 = 1 := by
        exact_mod_cast he
      simpa [Complex.normSq_zero] using ht
    let w : Circle := ⟨U.val 0 0,circle_mem_of_normSq _ ha⟩
    have hdet : U.val.det = 1 := U.property.2
    rw [Matrix.det_fin_two,c₀₁,zero_mul,sub_zero] at hdet
    have hd : U.val 1 1 = ((w⁻¹ : Circle) : ℂ) := by
      apply mul_left_cancel₀ (Circle.coe_ne_zero w)
      change U.val 0 0 * U.val 1 1 = (w : ℂ)*((w⁻¹ : Circle) : ℂ)
      rw [hdet,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
    refine ⟨w,Subtype.ext (Matrix.ext fun i j => ?_)⟩
    change U.val i j = phaseDiagonal w i j
    fin_cases i <;> fin_cases j
    · change U.val 0 0 = (w : ℂ)
      rfl
    · simpa [phaseDiagonal,Matrix.diagonal_apply] using c₀₁
    · simpa [phaseDiagonal,Matrix.diagonal_apply] using c₁₀
    · change U.val 1 1 = ((w⁻¹ : Circle) : ℂ)
      exact hd
  · rintro ⟨w,rfl⟩
    exact stockCircleTorus_commute w z

#print axioms phaseDiagonal_native_MEM
#print axioms stockCircleTorus_injective
#print axioms stockSU2_diag_centralizer
end CannasHarness.Smooth.Ch25SU2
