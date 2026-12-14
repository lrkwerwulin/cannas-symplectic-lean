import CannasHarness.Chapter14ActualAlternatingTwoAB
import CannasHarness.Chapter14ActualComplexSpectralSplit
import Mathlib.Tactic.Abel

/-!
# Alternating two-forms restricted to the actual signed kernels

The middle component is the real mixed complex bilinear pairing, with no
factor of two. Its unique alternating extension has a minus sign in the
reverse order. Both pure components are honest alternating maps.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace CannasHarness.Chapter14ActualComplexification
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

abbrev PosKernel (A : W →ₗ[ℂ] W) := cxType A Complex.I
abbrev NegKernel (A : W →ₗ[ℂ] W) := cxType A (-Complex.I)

variable (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)

abbrev posKernelMap : W →ₗ[ℂ] PosKernel A :=
  cxTypeMap A hA Complex.I Complex.I_mul_I

abbrev negKernelMap : W →ₗ[ℂ] NegKernel A :=
  cxTypeMap A hA (-Complex.I) cx_neg_I_mul_neg_I

@[simp] theorem pos_kernel_map_pos (x : PosKernel A) : posKernelMap A hA (x : W) = x := by
  apply Subtype.ext
  exact cx_project_fix A Complex.I Complex.I_mul_I ((cx_type_mem_iff A _ _).mp x.property)

@[simp] theorem neg_kernel_map_neg (x : NegKernel A) : negKernelMap A hA (x : W) = x := by
  apply Subtype.ext
  exact cx_project_fix A (-Complex.I) cx_neg_I_mul_neg_I ((cx_type_mem_iff A _ _).mp x.property)

@[simp] theorem pos_kernel_map_neg (x : NegKernel A) : posKernelMap A hA (x : W) = 0 := by
  apply Subtype.ext
  exact cx_project_kills_opposite A Complex.I Complex.I_mul_I
    ((cx_type_mem_iff A _ _).mp x.property)

@[simp] theorem neg_kernel_map_pos (x : PosKernel A) : negKernelMap A hA (x : W) = 0 := by
  apply Subtype.ext
  apply cx_project_kills_opposite A (-Complex.I) cx_neg_I_mul_neg_I
  simpa only [neg_neg] using (cx_type_mem_iff A _ _).mp x.property

def cxAltTwoRestrict20 (f : ActualAltTwo W) : ActualAltTwo (PosKernel A) :=
  f.compLinearMap (PosKernel A).subtype

def cxAltTwoRestrict11 (f : ActualAltTwo W) : ActualMixedPairing (PosKernel A) (NegKernel A) :=
  altTwoMixedRestrict (PosKernel A).subtype (NegKernel A).subtype f

def cxAltTwoRestrict02 (f : ActualAltTwo W) : ActualAltTwo (NegKernel A) :=
  f.compLinearMap (NegKernel A).subtype

theorem cx_alt_two_restrict20_eval (f : ActualAltTwo W) (x y : PosKernel A) :
    altTwoEval (cxAltTwoRestrict20 A f) x y = altTwoEval f (x : W) (y : W) :=
  altTwo_comp_eval f (PosKernel A).subtype x y

theorem cx_alt_two_restrict11_eval (f : ActualAltTwo W) (x : PosKernel A) (y : NegKernel A) :
    cxAltTwoRestrict11 A f x y = altTwoEval f (x : W) (y : W) :=
  altTwo_mixed_restrict_eval (PosKernel A).subtype (NegKernel A).subtype f x y

theorem cx_alt_two_restrict02_eval (f : ActualAltTwo W) (x y : NegKernel A) :
    altTwoEval (cxAltTwoRestrict02 A f) x y = altTwoEval f (x : W) (y : W) :=
  altTwo_comp_eval f (NegKernel A).subtype x y

def cxAltTwoExtend20 (f : ActualAltTwo (PosKernel A)) : ActualAltTwo W :=
  f.compLinearMap (posKernelMap A hA)

def cxAltTwoExtend11 (f : ActualMixedPairing (PosKernel A) (NegKernel A)) : ActualAltTwo W :=
  altTwoMixedExtension (posKernelMap A hA) (negKernelMap A hA) f

def cxAltTwoExtend02 (f : ActualAltTwo (NegKernel A)) : ActualAltTwo W :=
  f.compLinearMap (negKernelMap A hA)

theorem cx_alt_two_extend20_eval (f : ActualAltTwo (PosKernel A)) (x y : W) :
    altTwoEval (cxAltTwoExtend20 A hA f) x y =
      altTwoEval f (posKernelMap A hA x) (posKernelMap A hA y) :=
  altTwo_comp_eval f (posKernelMap A hA) x y

theorem cx_alt_two_extend11_eval (f : ActualMixedPairing (PosKernel A) (NegKernel A)) (x y : W) :
    altTwoEval (cxAltTwoExtend11 A hA f) x y =
      f (posKernelMap A hA x) (negKernelMap A hA y) -
      f (posKernelMap A hA y) (negKernelMap A hA x) :=
  altTwo_mixed_extension_eval (posKernelMap A hA) (negKernelMap A hA) f x y

theorem cx_alt_two_extend02_eval (f : ActualAltTwo (NegKernel A)) (x y : W) :
    altTwoEval (cxAltTwoExtend02 A hA f) x y =
      altTwoEval f (negKernelMap A hA x) (negKernelMap A hA y) :=
  altTwo_comp_eval f (negKernelMap A hA) x y

abbrev cxAltTwoComponents :=
  ActualAltTwo (PosKernel A) × ActualMixedPairing (PosKernel A) (NegKernel A) ×
    ActualAltTwo (NegKernel A)

def cxAltTwoAssemble (c : cxAltTwoComponents A) : ActualAltTwo W :=
  cxAltTwoExtend20 A hA c.1 + cxAltTwoExtend11 A hA c.2.1 + cxAltTwoExtend02 A hA c.2.2

theorem cx_alt_two_assemble_eval (c : cxAltTwoComponents A) (x y : W) :
    altTwoEval (cxAltTwoAssemble A hA c) x y =
      altTwoEval c.1 (posKernelMap A hA x) (posKernelMap A hA y) +
      (c.2.1 (posKernelMap A hA x) (negKernelMap A hA y) -
        c.2.1 (posKernelMap A hA y) (negKernelMap A hA x)) +
      altTwoEval c.2.2 (negKernelMap A hA x) (negKernelMap A hA y) := by
  change altTwoEval (cxAltTwoExtend20 A hA c.1) x y +
    altTwoEval (cxAltTwoExtend11 A hA c.2.1) x y +
    altTwoEval (cxAltTwoExtend02 A hA c.2.2) x y = _
  rw [cx_alt_two_extend20_eval,
    cx_alt_two_extend11_eval, cx_alt_two_extend02_eval]

def cxAltTwoSplit : ActualAltTwo W ≃ₗ[ℂ] cxAltTwoComponents A where
  toFun f := (cxAltTwoRestrict20 A f, cxAltTwoRestrict11 A f, cxAltTwoRestrict02 A f)
  invFun := cxAltTwoAssemble A hA
  left_inv f := by
    apply altTwo_ext
    intro x y
    rw [cx_alt_two_assemble_eval, cx_alt_two_restrict20_eval, cx_alt_two_restrict11_eval,
      cx_alt_two_restrict11_eval, cx_alt_two_restrict02_eval, sub_eq_add_neg, ← altTwo_eval_swap]
    have hx : (posKernelMap A hA x : W) + (negKernelMap A hA x : W) = x :=
      cx_project_sum A Complex.I x
    have hy : (posKernelMap A hA y : W) + (negKernelMap A hA y : W) = y :=
      cx_project_sum A Complex.I y
    conv_rhs => rw [← hx, ← hy]
    rw [altTwo_eval_add_left, altTwo_eval_add_right, altTwo_eval_add_right]
    abel
  right_inv c := by
    apply Prod.ext
    · apply altTwo_ext
      intro x y
      rw [cx_alt_two_restrict20_eval, cx_alt_two_assemble_eval]
      simp
    · apply Prod.ext
      · apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        rw [cx_alt_two_restrict11_eval, cx_alt_two_assemble_eval]
        simp
      · apply altTwo_ext
        intro x y
        rw [cx_alt_two_restrict02_eval, cx_alt_two_assemble_eval]
        simp
  map_add' f g := by
    apply Prod.ext
    · apply altTwo_ext
      intro x y
      rfl
    · apply Prod.ext
      · apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        rfl
      · apply altTwo_ext
        intro x y
        rfl
  map_smul' a f := by
    apply Prod.ext
    · apply altTwo_ext
      intro x y
      rfl
    · apply Prod.ext
      · apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        rfl
      · apply altTwo_ext
        intro x y
        rfl

theorem cx_alt_two_split_restrict20 (f : ActualAltTwo W) (x y : PosKernel A) :
    altTwoEval (cxAltTwoSplit A hA f).1 x y = altTwoEval f (x : W) (y : W) :=
  cx_alt_two_restrict20_eval A f x y

theorem cx_alt_two_split_restrict11 (f : ActualAltTwo W) (x : PosKernel A) (y : NegKernel A) :
    (cxAltTwoSplit A hA f).2.1 x y = altTwoEval f (x : W) (y : W) :=
  cx_alt_two_restrict11_eval A f x y

theorem cx_alt_two_split_restrict02 (f : ActualAltTwo W) (x y : NegKernel A) :
    altTwoEval (cxAltTwoSplit A hA f).2.2 x y = altTwoEval f (x : W) (y : W) :=
  cx_alt_two_restrict02_eval A f x y

theorem cx_alt_two_split_inverse (c : cxAltTwoComponents A) :
    (cxAltTwoSplit A hA).symm c =
      cxAltTwoExtend20 A hA c.1 + cxAltTwoExtend11 A hA c.2.1 + cxAltTwoExtend02 A hA c.2.2 :=
  rfl

#print axioms pos_kernel_map_pos
#print axioms neg_kernel_map_neg
#print axioms pos_kernel_map_neg
#print axioms neg_kernel_map_pos
#print axioms cxAltTwoRestrict20
#print axioms cxAltTwoRestrict11
#print axioms cxAltTwoRestrict02
#print axioms cxAltTwoExtend20
#print axioms cxAltTwoExtend11
#print axioms cxAltTwoExtend02
#print axioms cx_alt_two_extend20_eval
#print axioms cx_alt_two_extend11_eval
#print axioms cx_alt_two_extend02_eval
#print axioms cx_alt_two_assemble_eval
#print axioms cxAltTwoSplit
#print axioms cx_alt_two_split_restrict20
#print axioms cx_alt_two_split_restrict11
#print axioms cx_alt_two_split_restrict02
#print axioms cx_alt_two_split_inverse

end CannasHarness.Chapter14ActualComplexification
