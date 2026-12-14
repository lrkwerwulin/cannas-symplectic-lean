import CannasHarness.Chapter25ActualSU2TwoCommutatorAngularJet
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-! A genuine corrected path inside the literal genus-three relator
level for one paired mirror family of native special unitary curves. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
namespace CannasHarness.Smooth.Ch25SU2

theorem rationalSU2Path_neg_is_inverse (w : ℂ) (t : ℝ) :
    rationalSU2Path (-w) t = (rationalSU2Path w t)⁻¹ := by
  apply Subtype.ext
  rw [rationalSU2Path_inv_val]
  change su2Frame (su2CommNormalizer t (-w) : ℂ) ((su2CommNormalizer t (-w) : ℂ)*(t : ℂ)*(-w)) =
    su2Frame (su2CommNormalizer t w : ℂ) (-((su2CommNormalizer t w : ℂ)*(t : ℂ)*w))
  have he : su2CommNormalizer t (-w) = su2CommNormalizer t w := by
    simp [su2CommNormalizer,commutatorRadicand,Complex.normSq_neg]
  rw [he,mul_neg]

theorem su2PairedMirrorComm_inverse (a b : SU2) :
    su2PairCommutator (b*a*b⁻¹,b⁻¹) = (su2PairCommutator (a,b))⁻¹ := by
  unfold su2PairCommutator
  group

def correctedMirrorGenerator (u v : ℂ) (t : ℝ) : SU2 :=
  rationalSU2Path v t * rationalSU2Path u t * (rationalSU2Path v t)⁻¹

def correctedMirrorTuple (z : Circle) (u v : ℂ) (t : ℝ) : SurfacePresentationTuple3 :=
  ![(stockCircleTorus z,1),(rationalSU2Path u t,rationalSU2Path v t),
    (correctedMirrorGenerator u v t,(rationalSU2Path v t)⁻¹)]

theorem correctedMirrorTuple_exact_relator (z : Circle) (u v : ℂ) (t : ℝ) :
    genusThreeCommRelator (correctedMirrorTuple z u v t) = 1 := by
  have h₀ : su2PairCommutator (stockCircleTorus z,1) = 1 := by simp [su2PairCommutator]
  change su2PairCommutator (stockCircleTorus z,1) *
    su2PairCommutator (rationalSU2Path u t,rationalSU2Path v t) *
    su2PairCommutator (correctedMirrorGenerator u v t,(rationalSU2Path v t)⁻¹) = 1
  unfold correctedMirrorGenerator
  rw [h₀,one_mul,su2PairedMirrorComm_inverse,mul_inv_cancel]

def correctedMirrorLevelPath (z : Circle) (u v : ℂ) (t : ℝ) : GenusThreePresentationLevel :=
  ⟨correctedMirrorTuple z u v t,correctedMirrorTuple_exact_relator z u v t⟩

theorem correctedMirrorLevelPath_zero (z : Circle) (u v : ℂ) :
    correctedMirrorLevelPath z u v 0 = diagonalGenusThreeTuple z := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [correctedMirrorLevelPath,correctedMirrorTuple,correctedMirrorGenerator,
    diagonalGenusThreeTuple,rationalSU2Path_zero]

theorem correctedMirror_last_inverse_is_original (z : Circle) (u v : ℂ) (t : ℝ) :
    (correctedMirrorTuple z u v t 2).2 = (genusThreeCommutatorVariation z u v u (-v) t 2).2 :=
  (rationalSU2Path_neg_is_inverse v t).symm

private theorem matrix_normalizers_comm (x y : Matrix2) (t : ℝ) :
    (1+t • y)*(1+t • x) - (1+t • x)*(1+t • y) =
      t^2 • (y*x-x*y) := by
  simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    pow_two,smul_sub]
  abel

def correctedMirrorSecondFactor (u v : ℂ) (t : ℝ) : Matrix2 :=
  (su2CommNormalizer t u * su2CommNormalizer t v) •
    ((offDiagonalSkew v*offDiagonalSkew u - offDiagonalSkew u*offDiagonalSkew v) *
      ((rationalSU2Path v t)⁻¹).val)

theorem correctedMirrorGenerator_diff_exact (u v : ℂ) (t : ℝ) :
    (correctedMirrorGenerator u v t).val - (rationalSU2Path u t).val =
      t^2 • correctedMirrorSecondFactor u v t := by
  let a := rationalSU2Path u t
  let b := rationalSU2Path v t
  let ka := su2CommNormalizer t u
  let kb := su2CommNormalizer t v
  let X := offDiagonalSkew u
  let Y := offDiagonalSkew v
  have hb : b.val * b⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel b)
  have hc : b.val*a.val - a.val*b.val = (t^2*(ka*kb)) • (Y*X-X*Y) := by
    have ha : a.val = ka • (1+t • X) := rationalSU2Path_matrix u t
    have hs : b.val = kb • (1+t • Y) := rationalSU2Path_matrix v t
    calc
      _ = (ka*kb) • ((1+t • Y)*(1+t • X) - (1+t • X)*(1+t • Y)) := by
        rw [ha,hs]
        simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,mul_comm kb ka]
      _ = _ := by rw [matrix_normalizers_comm,smul_smul,mul_comm (ka*kb) (t^2)]
  change b.val*a.val*b⁻¹.val - a.val = t^2 • ((ka*kb) • ((Y*X-X*Y)*b⁻¹.val))
  calc
    _ = (b.val*a.val-a.val*b.val)*b⁻¹.val := by
      rw [Matrix.sub_mul,mul_assoc a.val,hb,mul_one]
    _ = _ := by rw [hc,Matrix.smul_mul,smul_smul]

#print axioms rationalSU2Path_neg_is_inverse
#print axioms su2PairedMirrorComm_inverse
#print axioms correctedMirrorTuple_exact_relator
#print axioms correctedMirrorLevelPath_zero
#print axioms correctedMirrorGenerator_diff_exact
end CannasHarness.Smooth.Ch25SU2
