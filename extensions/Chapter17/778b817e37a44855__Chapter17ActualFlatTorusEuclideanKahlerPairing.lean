import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Data.Fintype.BigOperators

/-! The genuine Euclidean real pairing used by the flat complex torus.
The printed complex wedge expression needs the i/2 real normalization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

noncomputable section
open scoped BigOperators ComplexConjugate

namespace CannasHarness.Ch17ActualFlatComplexTorus

variable {n : ℕ}

private def flatAmbientRe (j : Fin n) : (Fin n → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj j)

private def flatAmbientIm (j : Fin n) : (Fin n → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj j)

def flatEuclideanOmega (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin n, ((flatAmbientRe j).smulRight (flatAmbientIm j) -
    (flatAmbientIm j).smulRight (flatAmbientRe j))

def flatEuclideanJ (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Fin n → ℂ)).restrictScalars ℝ

theorem flatEuclideanJ_apply (u : Fin n → ℂ) (j : Fin n) :
    flatEuclideanJ n u j = Complex.I * u j := rfl

theorem flatEuclideanJ_sq (u : Fin n → ℂ) : flatEuclideanJ n (flatEuclideanJ n u) = -u := by
  funext j
  rw [flatEuclideanJ_apply,flatEuclideanJ_apply,← mul_assoc,Complex.I_mul_I,neg_one_mul,Pi.neg_apply]

theorem flatEuclideanOmega_slots (u v : Fin n → ℂ) :
    flatEuclideanOmega n u v =
      ∑ j : Fin n, ((u j).re*(v j).im-(u j).im*(v j).re) := by
  unfold flatEuclideanOmega
  rw [sum_apply,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

theorem flatEuclideanOmega_skew (u v : Fin n → ℂ) :
    flatEuclideanOmega n u v = -flatEuclideanOmega n v u := by
  rw [flatEuclideanOmega_slots,flatEuclideanOmega_slots,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem flatEuclideanOmega_J_compatible (u v : Fin n → ℂ) :
    flatEuclideanOmega n (flatEuclideanJ n u) (flatEuclideanJ n v) = flatEuclideanOmega n u v := by
  rw [flatEuclideanOmega_slots,flatEuclideanOmega_slots]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flatEuclideanJ_apply,Complex.I_mul_re,Complex.I_mul_im]
  ring

theorem flatEuclideanOmega_J_diagonal (u : Fin n → ℂ) :
    flatEuclideanOmega n u (flatEuclideanJ n u) = ∑ j : Fin n, Complex.normSq (u j) := by
  rw [flatEuclideanOmega_slots]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flatEuclideanJ_apply,Complex.I_mul_re,Complex.I_mul_im,Complex.normSq_apply]
  ring

theorem flatEuclideanOmega_J_positive (u : Fin n → ℂ) (hu : u ≠ 0) :
    0 < flatEuclideanOmega n u (flatEuclideanJ n u) := by
  rw [flatEuclideanOmega_J_diagonal]
  have hex : ∃ j : Fin n, u j≠0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨j,hj⟩ := hex
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩

theorem flatEuclideanOmega_complex_wedge_normalization (u v : Fin n → ℂ) :
    (↑(flatEuclideanOmega n u v) : ℂ) =
      (Complex.I * (↑((1:ℝ)/2):ℂ)) * ∑ j : Fin n, (u j * conj (v j)-v j * conj (u j)) := by
  rw [flatEuclideanOmega_slots,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im] <;> ring

#print axioms flatEuclideanJ_sq
#print axioms flatEuclideanOmega_slots
#print axioms flatEuclideanOmega_skew
#print axioms flatEuclideanOmega_J_compatible
#print axioms flatEuclideanOmega_J_diagonal
#print axioms flatEuclideanOmega_J_positive
#print axioms flatEuclideanOmega_complex_wedge_normalization

end CannasHarness.Ch17ActualFlatComplexTorus
