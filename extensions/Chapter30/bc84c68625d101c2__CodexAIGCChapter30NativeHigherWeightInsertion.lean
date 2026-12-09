import CannasHarness.CodexAIGCChapter30NativeHigherWeightBallIntegral

/-! Exact signed insertion rules in the native wedge, for radial
transgression at the actual outward sphere. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000

noncomputable section
open scoped BigOperators
open Set Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem curryLeft_wedgeCovector {k : ℕ} (a : E →L[ℝ] ℝ) (B : NativeAlt E (k+1)) (x : E) :
    (wedgeCovector a B).curryLeft x = a x • B - wedgeCovector a (B.curryLeft x) := by
  ext v
  change wedgeCovector a B (Fin.cons x v) = _
  rw [wedgeCovector_apply,Fin.sum_univ_succ,ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,wedgeCovector_apply]
  have hzero : Fin.removeNth (α := fun _ => E) (0:Fin (k+2)) (Fin.cons x v) = v := by
    funext i
    rfl
  have hsucc (i : Fin (k+1)) :
      Fin.removeNth (α := fun _ => E) i.succ (Fin.cons x v) = Fin.cons x (Fin.removeNth (α := fun _ => E) i v) := by
    funext j
    refine Fin.cases ?_ (fun r => ?_) j
    · rw [Fin.removeNth_apply,Fin.succ_succAbove_zero]
      rfl
    · rw [Fin.removeNth_apply,Fin.succ_succAbove_succ]
      rfl
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.cons_zero,hzero,Fin.val_succ,
    pow_succ,mul_neg,mul_one,neg_mul,Fin.cons_succ,hsucc,curryLeft_apply_apply,Finset.sum_neg_distrib]
  have hcons (u : Fin k → E) : Fin.cons x u = Matrix.vecCons x u := by
    funext t
    refine Fin.cases ?_ (fun j => ?_) t <;> rfl
  simp_rw [hcons]
  ring

def wedgeCovector_leftLinear {k : ℕ} (B : NativeAlt E k) :
    (E →L[ℝ] ℝ) →ₗ[ℝ] NativeAlt E (k+1) where
  toFun a := wedgeCovector a B
  map_add' a b := by
    ext v
    simp only [wedgeCovector_apply,_root_.add_apply,ContinuousAlternatingMap.add_apply,
      add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' r a := by
    ext v
    simp only [wedgeCovector_apply,_root_.smul_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_assoc,mul_left_comm _ r _,← Finset.mul_sum]

def wedgeCovector_rightLinear {k : ℕ} (a : E →L[ℝ] ℝ) :
    NativeAlt E k →ₗ[ℝ] NativeAlt E (k+1) where
  toFun B := wedgeCovector a B
  map_add' B C := by
    ext v
    simp only [wedgeCovector_apply,ContinuousAlternatingMap.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r B := by
    ext v
    simp only [wedgeCovector_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ r _, ← Finset.mul_sum]

private theorem wedgeCovector_doubleAlt {k : ℕ} (a b : E →L[ℝ] ℝ) (B : NativeAlt E k) :
    wedgeCovector a (wedgeCovector b B) = doubleAlt k (a.smulRight (b.smulRight B)) := by
  ext v
  rw [wedgeCovector_apply,doubleAlt_apply,alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let T := b.smulRight B
  change (-1 : ℝ)^i.val * (a (v i)*wedgeCovector b B (i.removeNth v)) =
    (-1 : ℤ)^i.val • alternatizeUncurryFin (a (v i) • T) (i.removeNth v)
  have h (f : E →L[ℝ] NativeAlt E k) (r : ℝ) :
      alternatizeUncurryFin (r • f) = r • alternatizeUncurryFin f :=
    map_smul (alternatizeUncurryFinCLM ℝ E ℝ) r f
  rw [h]
  change (-1 : ℝ)^i.val * (a (v i)*wedgeCovector b B (i.removeNth v)) =
    (-1 : ℤ)^i.val • (a (v i)*wedgeCovector b B (i.removeNth v))
  rw [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem wedgeCovector_swap {k : ℕ} (a b : E →L[ℝ] ℝ) (B : NativeAlt E k) :
    wedgeCovector a (wedgeCovector b B) = -wedgeCovector b (wedgeCovector a B) := by
  rw [wedgeCovector_doubleAlt,wedgeCovector_doubleAlt]
  let T := b.smulRight (a.smulRight B)
  have h : a.smulRight (b.smulRight B) = T.flip := by
    ext1 u
    ext1 v
    change a u • b v • B = b v • a u • B
    rw [smul_smul,smul_smul,mul_comm (a u)]
  rw [h,doubleAlt_flip]

/-- A continuous 1-covector passes through the actual wedge by a
decomposable 2-form with positive sign. -/
theorem wedgeTwo_decomposable_commute {k : ℕ} (a b c : E →L[ℝ] ℝ) (B : NativeAlt E k) :
    wedgeTwo (covectorVolume 2 ![a,b]) (wedgeCovector c B) =
      wedgeCovector c (wedgeTwo (covectorVolume 2 ![a,b]) B) := by
  rw [wedgeTwo_covectorVolume_two,wedgeTwo_covectorVolume_two,wedgeCovector_swap b c B]
  change wedgeCovector_rightLinear a (-wedgeCovector c (wedgeCovector b B)) =
    wedgeCovector c (wedgeCovector a (wedgeCovector b B))
  rw [map_neg]
  change -wedgeCovector a (wedgeCovector c (wedgeCovector b B)) = _
  rw [wedgeCovector_swap a c,neg_neg]

end CannasHarness.Smooth.NativeHigherWeight
