import CannasHarness.Chapter30ActualSkewDarbouxBasis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! Recover the absolute Pfaffian of the actual normalized top
exterior power by using the same basis change on the form and its
skew matrix. This proves the sign-independent density identity,
including on arbitrary frames and the dimension-zero case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Set Function Module Matrix
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30ActualTopWedge

variable {V X I : Type*} [AddCommGroup V] [Module ℝ V]

def actualPairingMatrix (B : LinearMap.BilinForm ℝ V) (v : X→V) : Matrix X X ℝ :=
  fun i j => B (v i) (v j)

@[simp] theorem actual_pairing_matrix_apply (B : LinearMap.BilinForm ℝ V) (v : X→V) (i j : X) :
    actualPairingMatrix B v i j=B (v i) (v j) := rfl

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem actual_pairing_matrix_basis_congruence
    (B : LinearMap.BilinForm ℝ V) (b : Basis I ℝ V) (v : I→V) :
    actualPairingMatrix B v = (b.toMatrix v)ᵀ * actualPairingMatrix B b * (b.toMatrix v) := by
  ext i j
  simp only [actual_pairing_matrix_apply,Matrix.mul_apply,Matrix.transpose_apply,Basis.toMatrix_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (x y : V) : B x y =
      ∑ k : I, ∑ l : I, b.repr x k * B (b k) (b l) * b.repr y l := by
    calc
      B x y = B (∑ k : I, b.repr x k • b k) (∑ l : I, b.repr y l • b l) :=
        congrArg₂ (fun u z => B u z) (b.sum_repr x).symm (b.sum_repr y).symm
      _ = _ := by
        rw [LinearMap.map_sum₂]
        apply Finset.sum_congr rfl
        intro k _
        rw [B.smul_left,map_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [B.smul_right]
        ring
  exact h _ _

private theorem actual_normalized_top_wedge_sq_eq_det_of_canonical_basis
    (B : LinearMap.BilinForm ℝ V) (b : Basis (I×Bool) ℝ V)
    (hb : ∀ p q : I×Bool, B (b p) (b q)=canonicalPairedSkew I p q) (v : (I×Bool)→V) :
    (actualNormalizedPairedTopWedge B v)^2=Matrix.det (actualPairingMatrix B v) := by
  have hM : actualPairingMatrix B b=canonicalPairedSkew I := Matrix.ext hb
  rw [actual_normalized_paired_top_wedge_change_basis B b v,
    actual_normalized_top_wedge_canonical_evaluation B b hb,one_mul,
    actual_pairing_matrix_basis_congruence B b v,hM,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,actual_canonical_paired_skew_det_one,mul_one,pow_two]

variable [Module.Finite ℝ V]

omit [Fintype I] [DecidableEq I] in
theorem actual_nondegenerate_normalized_top_wedge_sq_eq_skew_det
    (n : ℕ) (hDim : Module.finrank ℝ V=2*n)
    (B : LinearMap.BilinForm ℝ V) (hAlt : B.IsAlt)
    (hND : ∀ u : V, (∀ v : V, B u v=0) → u=0)
    (v : (Fin n×Bool)→V) :
    (actualNormalizedPairedTopWedge B v)^2=Matrix.det (actualPairingMatrix B v) := by
  obtain ⟨b,hb⟩ := actual_nondegenerate_paired_darboux_basis n B hAlt hND hDim
  exact actual_normalized_top_wedge_sq_eq_det_of_canonical_basis B b hb v

omit [Fintype I] [DecidableEq I] in
theorem actual_nondegenerate_sqrt_skew_det_eq_abs_normalized_top_wedge
    (n : ℕ) (hDim : Module.finrank ℝ V=2*n)
    (B : LinearMap.BilinForm ℝ V) (hAlt : B.IsAlt)
    (hND : ∀ u : V, (∀ v : V, B u v=0) → u=0)
    (v : (Fin n×Bool)→V) :
    Real.sqrt (Matrix.det (actualPairingMatrix B v)) =
      |actualNormalizedPairedTopWedge B v| := by
  rw [←actual_nondegenerate_normalized_top_wedge_sq_eq_skew_det n hDim B hAlt hND v,
    Real.sqrt_sq_eq_abs]

#print axioms actual_pairing_matrix_basis_congruence
#print axioms actual_nondegenerate_normalized_top_wedge_sq_eq_skew_det
#print axioms actual_nondegenerate_sqrt_skew_det_eq_abs_normalized_top_wedge
end CannasHarness.Smooth.Ch30ActualTopWedge
