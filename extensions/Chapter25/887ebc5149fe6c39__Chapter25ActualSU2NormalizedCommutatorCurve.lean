import CannasHarness.Chapter25ActualSU2ReducibleTupleTransverse

/-! Genuine special unitary rational-normalized paths and the exact
matrix form of one commutator of two such paths. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open ComplexConjugate
namespace CannasHarness.Smooth.Ch25SU2

def su2Frame (a b : ℂ) : Matrix2 := !![a,b;-conj b,conj a]

theorem su2Frame_mul (a b c d : ℂ) :
    su2Frame a b * su2Frame c d =
      su2Frame (a*c-b*conj d) (a*d+b*conj c) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Frame,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem su2Frame_star (a b : ℂ) : star (su2Frame a b) = su2Frame (conj a) (-b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [su2Frame]

theorem su2Frame_mem (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    su2Frame a b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hn : a*conj a + b*conj b = 1 := by
    rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,h,Complex.ofReal_one]
  have hI : su2Frame 1 0 = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [su2Frame]
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,?_⟩
  · rw [su2Frame_star,su2Frame_mul]
    simp only [map_neg,Complex.conj_conj,mul_neg,sub_neg_eq_add,hn,neg_add_eq_sub]
    rw [mul_comm a b,sub_self,hI]
  · have hh : (su2Frame a b).det = a*conj a + b*conj b := by
      rw [Matrix.det_fin_two]
      change a*conj a - b*(-conj b) = _
      ring
    exact hh.trans hn

def commutatorRadicand (t : ℝ) (w : ℂ) : ℝ := 1+t^2*Complex.normSq w

theorem commutatorRadicand_pos (t : ℝ) (w : ℂ) : 0 < commutatorRadicand t w := by
  unfold commutatorRadicand
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg t) (Complex.normSq_nonneg w))

def su2CommNormalizer (t : ℝ) (w : ℂ) : ℝ := (Real.sqrt (commutatorRadicand t w))⁻¹

theorem su2CommNormalizer_square (t : ℝ) (w : ℂ) :
    su2CommNormalizer t w ^ 2 * commutatorRadicand t w = 1 := by
  unfold su2CommNormalizer
  rw [inv_pow,Real.sq_sqrt (commutatorRadicand_pos t w).le,
    inv_mul_cancel₀ (ne_of_gt (commutatorRadicand_pos t w))]

theorem su2CommNormalizer_continuous (w : ℂ) :
    Continuous (fun t : ℝ => su2CommNormalizer t w) :=
  (Real.continuous_sqrt.comp (continuous_const.add
    ((continuous_id.pow 2).mul continuous_const))).inv₀
      (fun t => ne_of_gt (Real.sqrt_pos.mpr (commutatorRadicand_pos t w)))

theorem su2CommNormalizer_zero (w : ℂ) : su2CommNormalizer 0 w = 1 := by
  simp [su2CommNormalizer,commutatorRadicand]

def rationalSU2Path (w : ℂ) (t : ℝ) : SU2 :=
  let k := su2CommNormalizer t w
  ⟨su2Frame (k : ℂ) ((k : ℂ)*(t : ℂ)*w),su2Frame_mem _ _ (by
    calc
      _ = k^2 * commutatorRadicand t w := by
        simp only [k,commutatorRadicand,Complex.normSq_mul,Complex.normSq_ofReal]
        ring
      _ = 1 := su2CommNormalizer_square t w)⟩

theorem rationalSU2Path_matrix (w : ℂ) (t : ℝ) :
    (rationalSU2Path w t).val =
      su2CommNormalizer t w • ((1 : Matrix2) + t • offDiagonalSkew w) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rationalSU2Path,su2Frame,offDiagonalSkew,Matrix.smul_apply,Complex.real_smul,
      Matrix.add_apply] <;> ring

theorem rationalSU2Path_zero (w : ℂ) : rationalSU2Path w 0 = 1 := by
  apply Subtype.ext
  change (rationalSU2Path w 0).val = (1 : Matrix2)
  rw [rationalSU2Path_matrix,su2CommNormalizer_zero]
  simp

theorem rationalSU2Path_inv_val (w : ℂ) (t : ℝ) :
    ((rationalSU2Path w t)⁻¹).val =
      su2Frame (su2CommNormalizer t w : ℂ)
        (-((su2CommNormalizer t w : ℂ)*(t : ℂ)*w)) := by
  change star (su2Frame (su2CommNormalizer t w : ℂ)
    ((su2CommNormalizer t w : ℂ)*(t : ℂ)*w)) = _
  rw [su2Frame_star,Complex.conj_ofReal]

def commutatorScalar (t : ℝ) (u v : ℂ) : ℂ :=
  (su2CommNormalizer t u : ℂ)^2*(su2CommNormalizer t v : ℂ)^2

def commutatorBeta (u v : ℂ) : ℂ := v*conj u-u*conj v

def commutatorRemainderDiag (u v : ℂ) : ℂ :=
  u^2*(conj v)^2-(u*conj u)*(v*conj v)

def commutatorGamma (u v : ℂ) : ℂ :=
  u^2*conj v-(u*conj u+v*conj u-u*conj v)*v

def commutatorSecondCurve (t : ℝ) (u v : ℂ) : ℂ :=
  commutatorScalar t u v*(commutatorBeta u v+(t : ℂ)^2*commutatorRemainderDiag u v)

def commutatorThirdCurve (t : ℝ) (u v : ℂ) : ℂ :=
  commutatorScalar t u v*commutatorGamma u v

private def commutatorDenom (t : ℝ) (u v : ℂ) : ℂ :=
  (1+(t : ℂ)^2*(u*conj u))*(1+(t : ℂ)^2*(v*conj v))

private theorem commutatorScalar_denom (t : ℝ) (u v : ℂ) :
    commutatorScalar t u v * commutatorDenom t u v = 1 := by
  have ha (w : ℂ) : (su2CommNormalizer t w : ℂ)^2 * (1+(t : ℂ)^2*(w*conj w)) = 1 := by
    rw [Complex.mul_conj]
    exact_mod_cast (su2CommNormalizer_square t w)
  calc
    _ = ((su2CommNormalizer t u : ℂ)^2 * (1+(t : ℂ)^2*(u*conj u))) *
        ((su2CommNormalizer t v : ℂ)^2 * (1+(t : ℂ)^2*(v*conj v))) := by
      unfold commutatorScalar commutatorDenom
      ring
    _ = 1 := by rw [ha,ha,one_mul]

theorem normalized_su2_commutator_exact (t : ℝ) (u v : ℂ) :
    (su2PairCommutator (rationalSU2Path u t,rationalSU2Path v t)).val =
      su2Frame (1+(t : ℂ)^2*commutatorSecondCurve t u v)
        ((t : ℂ)^3*commutatorThirdCurve t u v) := by
  calc
    _ = su2Frame (commutatorScalar t u v *
          (commutatorDenom t u v+(t : ℂ)^2*commutatorBeta u v+
            (t : ℂ)^4*commutatorRemainderDiag u v))
          (commutatorScalar t u v*((t : ℂ)^3*commutatorGamma u v)) := by
      change (rationalSU2Path u t).val * (rationalSU2Path v t).val *
        ((rationalSU2Path u t)⁻¹).val * ((rationalSU2Path v t)⁻¹).val = _
      rw [rationalSU2Path_inv_val,rationalSU2Path_inv_val]
      change su2Frame (su2CommNormalizer t u : ℂ) ((su2CommNormalizer t u : ℂ)*(t : ℂ)*u) *
        su2Frame (su2CommNormalizer t v : ℂ) ((su2CommNormalizer t v : ℂ)*(t : ℂ)*v) *
        su2Frame (su2CommNormalizer t u : ℂ) (-((su2CommNormalizer t u : ℂ)*(t : ℂ)*u)) *
        su2Frame (su2CommNormalizer t v : ℂ) (-((su2CommNormalizer t v : ℂ)*(t : ℂ)*v)) = _
      simp only [su2Frame_mul]
      apply congrArg₂ su2Frame <;>
        simp only [commutatorScalar,commutatorDenom,commutatorBeta,commutatorRemainderDiag,
          commutatorGamma,map_mul,map_neg,Complex.conj_ofReal] <;>
        ring
    _ = _ := by
      apply congrArg₂ su2Frame
      · rw [mul_add,mul_add,commutatorScalar_denom]
        unfold commutatorSecondCurve
        ring
      · unfold commutatorThirdCurve
        ring

#print axioms su2Frame_mem
#print axioms rationalSU2Path_matrix
#print axioms rationalSU2Path_zero
#print axioms rationalSU2Path_inv_val
#print axioms normalized_su2_commutator_exact
end CannasHarness.Smooth.Ch25SU2
