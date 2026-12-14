import CannasHarness.Chapter14ActualNativeComplexCotangent

/-!
# Conjugation of the actual complexified tangent and cotangent

The real-linear tensor conjugation is antilinear for the actual complex
scalar action. It commutes with a real scalar extension but conjugates its
eigenvalue, and on the actual cotangent it is characterized by the original
canonical pairing, not by using a substitute real-domain carrier.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open scoped TensorProduct ComplexConjugate
namespace CannasHarness.Chapter14ActualComplexification

section TensorConjugation
variable (V : Type*) [AddCommGroup V] [Module ℝ V]

def cxTensorConj : Cx V ≃ₗ[ℝ] Cx V :=
  TensorProduct.congr Complex.conjAe.toLinearEquiv (LinearEquiv.refl ℝ V)

@[simp] theorem cx_tensor_conj_tmul (a : ℂ) (v : V) :
    cxTensorConj V (a ⊗ₜ[ℝ] v) = conj a ⊗ₜ[ℝ] v :=
  TensorProduct.congr_tmul _ _ _ _

@[simp] theorem cx_tensor_conj_twice (z : Cx V) : cxTensorConj V (cxTensorConj V z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [cx_tensor_conj_tmul, cx_tensor_conj_tmul]
    exact congrArg (fun a : ℂ => a ⊗ₜ[ℝ] v) (star_star a)
  | add x y hx hy => simp only [map_add, hx, hy]

theorem cx_tensor_conj_smul (a : ℂ) (z : Cx V) :
    cxTensorConj V (a • z) = conj a • cxTensorConj V z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
    rw [TensorProduct.smul_tmul', cx_tensor_conj_tmul, cx_tensor_conj_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem cx_tensor_conj_commutes_extend (J : V →ₗ[ℝ] V) (z : Cx V) :
    cxTensorConj V (cxExtend V J z) = cxExtend V J (cxTensorConj V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp only [cx_extend_tmul, cx_tensor_conj_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem cx_tensor_conj_mem_type (J : V →ₗ[ℝ] V) (mu : ℂ)
    {z : Cx V} (hz : z ∈ cxType (cxExtend V J) mu) :
    cxTensorConj V z ∈ cxType (cxExtend V J) (conj mu) := by
  apply (cx_type_mem_iff _ _ _).mpr
  rw [← cx_tensor_conj_commutes_extend, (cx_type_mem_iff _ _ _).mp hz, cx_tensor_conj_smul]

def cxTensorConjPos (J : V →ₗ[ℝ] V) (z : cxType (cxExtend V J) Complex.I) :
    cxType (cxExtend V J) (-Complex.I) :=
  ⟨cxTensorConj V z.val, by simpa using cx_tensor_conj_mem_type V J Complex.I z.property⟩

def cxTensorConjNeg (J : V →ₗ[ℝ] V) (z : cxType (cxExtend V J) (-Complex.I)) :
    cxType (cxExtend V J) Complex.I :=
  ⟨cxTensorConj V z.val, by
    simpa only [Complex.conj_neg_I] using cx_tensor_conj_mem_type V J (-Complex.I) z.property⟩

theorem cx_tensor_conj_pos_neg_inverse (J : V →ₗ[ℝ] V) :
    Function.LeftInverse (cxTensorConjNeg V J) (cxTensorConjPos V J) ∧
    Function.RightInverse (cxTensorConjNeg V J) (cxTensorConjPos V J) := by
  constructor <;> intro z <;> apply Subtype.ext <;> exact cx_tensor_conj_twice V z.val

def cxTensorSignedConjEquiv (J : V →ₗ[ℝ] V) :
    cxType (cxExtend V J) Complex.I ≃ₛₗ[starRingEnd ℂ] cxType (cxExtend V J) (-Complex.I) where
  toFun := cxTensorConjPos V J
  invFun := cxTensorConjNeg V J
  left_inv := (cx_tensor_conj_pos_neg_inverse V J).1
  right_inv := (cx_tensor_conj_pos_neg_inverse V J).2
  map_add' u v := Subtype.ext (map_add (cxTensorConj V) u.val v.val)
  map_smul' c u := Subtype.ext (cx_tensor_conj_smul V c u.val)

def cxConjDual (f : TensorDual V) : TensorDual V where
  toFun z := conj (f (cxTensorConj V z))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' a z := by
    change conj (f (cxTensorConj V (a • z))) = a * conj (f (cxTensorConj V z))
    rw [cx_tensor_conj_smul, map_smul, smul_eq_mul, map_mul]
    change star (star a) * _ = _
    rw [star_star]

@[simp] theorem cx_conj_dual_apply (f : TensorDual V) (z : Cx V) :
    cxConjDual V f z = conj (f (cxTensorConj V z)) := rfl

theorem cx_conj_dual_add (f g : TensorDual V) :
    cxConjDual V (f+g) = cxConjDual V f + cxConjDual V g := by
  apply LinearMap.ext
  intro z
  simp only [cx_conj_dual_apply, LinearMap.add_apply, map_add]

theorem cx_conj_dual_twice (f : TensorDual V) : cxConjDual V (cxConjDual V f) = f := by
  apply LinearMap.ext
  intro z
  simp only [cx_conj_dual_apply, cx_tensor_conj_twice]
  exact star_star (f z)

end TensorConjugation

section ActualCotangent

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V)

abbrev PosTensorCot := cxType (cxNativeCotangentOperator V J) Complex.I
abbrev NegTensorCot := cxType (cxNativeCotangentOperator V J) (-Complex.I)

def cxCotConjPos : PosTensorCot V J → NegTensorCot V J :=
  cxTensorConjPos (NativeRealCotangent V) (cxNativeRealTranspose V J)

def cxCotConjNeg : NegTensorCot V J → PosTensorCot V J :=
  cxTensorConjNeg (NativeRealCotangent V) (cxNativeRealTranspose V J)

theorem cx_cot_conj_pos_neg_inverse :
    Function.LeftInverse (cxCotConjNeg V J) (cxCotConjPos V J) ∧
    Function.RightInverse (cxCotConjNeg V J) (cxCotConjPos V J) :=
  cx_tensor_conj_pos_neg_inverse (NativeRealCotangent V) (cxNativeRealTranspose V J)

def cxCotSignedConjEquiv : (PosTensorCot V J) ≃ₛₗ[starRingEnd ℂ] (NegTensorCot V J) :=
  cxTensorSignedConjEquiv (NativeRealCotangent V) (cxNativeRealTranspose V J)

variable [FiniteDimensional ℝ V]

theorem cx_native_cotangent_conj_compare (f : NativeComplexCotangent V) :
    cxNativeCotangentCompare V (cxTensorConj (NativeRealCotangent V) f) =
      cxConjDual V (cxNativeCotangentCompare V f) := by
  induction f using TensorProduct.induction_on with
  | zero =>
    apply LinearMap.ext
    intro x
    simp only [map_zero, cx_conj_dual_apply, LinearMap.zero_apply]
  | tmul a f =>
    apply TensorProduct.AlgebraTensorModule.ext
    intro b v
    rw [cx_tensor_conj_tmul, cx_native_cotangent_pair_tmul, cx_conj_dual_apply,
      cx_tensor_conj_tmul, cx_native_cotangent_pair_tmul, map_mul, map_mul, Complex.conj_ofReal]
    have hb : conj (conj b) = b := star_star b
    rw [hb]
  | add u v hu hv => simp only [map_add, hu, hv, cx_conj_dual_add]

theorem cx_native_cotangent_conj_eval (f : NativeComplexCotangent V) (z : Cx V) :
    cxNativeCotangentCompare V (cxTensorConj (NativeRealCotangent V) f) z =
      conj (cxNativeCotangentCompare V f (cxTensorConj V z)) :=
  DFunLike.congr_fun (cx_native_cotangent_conj_compare V f) z

theorem cx_cot_conj_pos_eval (p : PosTensorCot V J) (z : Cx V) :
    cxNativeCotangentCompare V (cxCotConjPos V J p).val z =
      conj (cxNativeCotangentCompare V p.val (cxTensorConj V z)) :=
  cx_native_cotangent_conj_eval V p.val z

theorem cx_cot_conj_neg_eval (p : NegTensorCot V J) (z : Cx V) :
    cxNativeCotangentCompare V (cxCotConjNeg V J p).val z =
      conj (cxNativeCotangentCompare V p.val (cxTensorConj V z)) :=
  cx_native_cotangent_conj_eval V p.val z

end ActualCotangent

#print axioms cxTensorConj
#print axioms cx_tensor_conj_tmul
#print axioms cx_tensor_conj_twice
#print axioms cx_tensor_conj_smul
#print axioms cx_tensor_conj_commutes_extend
#print axioms cx_tensor_conj_mem_type
#print axioms cxTensorConjPos
#print axioms cxTensorConjNeg
#print axioms cx_tensor_conj_pos_neg_inverse
#print axioms cxTensorSignedConjEquiv
#print axioms cxConjDual
#print axioms cx_conj_dual_twice
#print axioms cxCotConjPos
#print axioms cxCotConjNeg
#print axioms cx_cot_conj_pos_neg_inverse
#print axioms cxCotSignedConjEquiv
#print axioms cx_native_cotangent_conj_compare
#print axioms cx_native_cotangent_conj_eval
#print axioms cx_cot_conj_pos_eval
#print axioms cx_cot_conj_neg_eval

end CannasHarness.Chapter14ActualComplexification
