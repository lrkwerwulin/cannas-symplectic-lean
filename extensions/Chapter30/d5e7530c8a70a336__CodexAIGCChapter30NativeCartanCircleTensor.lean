import CannasHarness.CodexAIGCChapter30NativeCartanCircleForms
import CannasHarness.CodexAIGCChapter30NativeCartanPointCohomology

/-! The actual invariant differential form tensor of the multiplication
circle. The circle contraction uses the normalized generator and
therefore the Cartan differential of θ is −X, in radian units. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

open scoped Manifold ContDiff TensorProduct Polynomial
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPoint (pointCartanWeight pointCartanWeight_mul pointCartan_X_has_degree_two)

namespace CannasHarness.Smooth.Ch30CartanCircle

private theorem circlePullback_add (k : ℕ) (g : Circle) (α β : CircleForm k) :
    Form.pullback (E := CircleModel) (circleLeft g) (α+β) =
      Form.pullback (E := CircleModel) (circleLeft g) α +
      Form.pullback (E := CircleModel) (circleLeft g) β := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem circlePullback_smul (k : ℕ) (g : Circle) (r : ℝ) (α : CircleForm k) :
    Form.pullback (E := CircleModel) (circleLeft g) (r • α) =
      r • Form.pullback (E := CircleModel) (circleLeft g) α := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

def cartanCircleInvariantForms (k : ℕ) : Submodule ℝ (CircleForm k) where
  carrier := {α | CartanCircleInvariant k α}
  zero_mem' := by
    intro g
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  add_mem' {α β} hα hβ := by
    intro g
    rw [circlePullback_add,hα g,hβ g]
  smul_mem' r α hα := by
    intro g
    rw [circlePullback_smul,hα g]

theorem cartanCircleInvariantForms_smooth (k : ℕ) (α : cartanCircleInvariantForms k) :
    Form.IsSmooth α.val := by
  cases k with
  | zero =>
    rw [cartanCircleInvariant_zero α.val α.property]
    exact cartanCircleConstant_isSmooth _
  | succ k =>
    cases k with
    | zero =>
      rw [cartanCircleInvariant_one α.val α.property]
      intro p
      let r := cartanCircleOneValue α.val 1
      have e : Form.inChart (r • cartanCircleTheta) p = r • Form.inChart cartanCircleTheta p := by
        funext x
        apply ContinuousAlternatingMap.ext
        intro v
        rfl
      rw [e]
      exact (cartanCircleTheta_isSmooth p).const_smul r
    | succ k =>
      rw [cartanCircle_highForm_zero k α.val]
      intro p
      have e : Form.inChart (0 : CircleForm (k+2)) p = 0 := by
        funext x
        apply ContinuousAlternatingMap.ext
        intro v
        rfl
      rw [e]
      exact contDiffOn_const

def cartanCircleZeroInvariantEquiv : cartanCircleInvariantForms 0 ≃ₗ[ℝ] ℝ where
  toFun α := cartanCircleZeroValue α.val 1
  invFun r := ⟨cartanCircleConstant r,cartanCircleConstant_invariant r⟩
  left_inv α := Subtype.ext (cartanCircleInvariant_zero α.val α.property).symm
  right_inv r := cartanCircleConstant_value r 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cartanCircleOneInvariantEquiv : cartanCircleInvariantForms 1 ≃ₗ[ℝ] ℝ where
  toFun α := cartanCircleOneValue α.val 1
  invFun r := ⟨r • cartanCircleTheta,by
    intro g
    rw [circlePullback_smul,cartanCircleTheta_invariant]⟩
  left_inv α := Subtype.ext (cartanCircleInvariant_one α.val α.property).symm
  right_inv r := by
    change r * Form.eval₁ cartanCircleTheta 1 (cartanCircleGenerator 1) = r
    rw [cartanCircleTheta_generator,mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cartanCircleInvariant_d_zero0 (α : cartanCircleInvariantForms 0) :
    Form.exteriorDerivative α.val = 0 := by
  rw [cartanCircleInvariant_zero α.val α.property,cartanCircleConstant_exteriorDerivative]

theorem cartanCircleInvariant_d_zero1 (α : cartanCircleInvariantForms 1) :
    Form.exteriorDerivative α.val = 0 :=
  cartanCircle_highForm_zero 0 _

/-- Literal normalized generator insertion into invariant one-forms. -/
def cartanCircleContraction : cartanCircleInvariantForms 1 →ₗ[ℝ] cartanCircleInvariantForms 0 :=
  cartanCircleZeroInvariantEquiv.symm.toLinearMap.comp cartanCircleOneInvariantEquiv.toLinearMap

theorem cartanCircleContraction_eval (α : cartanCircleInvariantForms 1) (p : Circle) :
    cartanCircleZeroValue (cartanCircleContraction α).val p =
      Form.eval₁ α.val p (cartanCircleGenerator p) := by
  let r := cartanCircleOneValue α.val 1
  have hr : α.val = r • cartanCircleTheta := cartanCircleInvariant_one α.val α.property
  change cartanCircleZeroValue (cartanCircleConstant r) p = _
  rw [cartanCircleConstant_value]
  have h := congrArg (fun β : CircleForm 1 ↦ Form.eval₁ β p (cartanCircleGenerator p)) hr
  change Form.eval₁ α.val p (cartanCircleGenerator p) =
    r*Form.eval₁ cartanCircleTheta p (cartanCircleGenerator p) at h
  rw [cartanCircleTheta_generator,mul_one] at h
  exact h.symm

def cartanCircleNormalizedTheta : cartanCircleInvariantForms 1 :=
  ⟨cartanCircleTheta,cartanCircleTheta_invariant⟩

theorem cartanCircleContraction_theta :
    cartanCircleContraction cartanCircleNormalizedTheta = cartanCircleZeroInvariantEquiv.symm (1:ℝ) := by
  apply cartanCircleZeroInvariantEquiv.injective
  change cartanCircleZeroInvariantEquiv
    (cartanCircleZeroInvariantEquiv.symm (cartanCircleOneInvariantEquiv cartanCircleNormalizedTheta)) =
    cartanCircleZeroInvariantEquiv (cartanCircleZeroInvariantEquiv.symm 1)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact cartanCircleTheta_generator 1

abbrev CartanCircleEvenTensor := cartanCircleInvariantForms 0 ⊗[ℝ] Polynomial ℂ
abbrev CartanCircleOddTensor := cartanCircleInvariantForms 1 ⊗[ℝ] Polynomial ℂ

def cartanCircleEvenTensorEquiv : CartanCircleEvenTensor ≃ₗ[ℝ] Polynomial ℂ :=
  (TensorProduct.congr cartanCircleZeroInvariantEquiv (LinearEquiv.refl ℝ (Polynomial ℂ))).trans
    (TensorProduct.lid ℝ (Polynomial ℂ))

def cartanCircleOddTensorEquiv : CartanCircleOddTensor ≃ₗ[ℝ] Polynomial ℂ :=
  (TensorProduct.congr cartanCircleOneInvariantEquiv (LinearEquiv.refl ℝ (Polynomial ℂ))).trans
    (TensorProduct.lid ℝ (Polynomial ℂ))

theorem cartanCircleEvenTensor_tmul (α : cartanCircleInvariantForms 0) (p : Polynomial ℂ) :
    cartanCircleEvenTensorEquiv (α ⊗ₜ[ℝ] p) = cartanCircleZeroInvariantEquiv α • p := by
  change TensorProduct.lid ℝ (Polynomial ℂ)
    (TensorProduct.congr cartanCircleZeroInvariantEquiv (LinearEquiv.refl ℝ (Polynomial ℂ))
      (α ⊗ₜ[ℝ] p)) = _
  rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply,TensorProduct.lid_tmul]

theorem cartanCircleOddTensor_tmul (α : cartanCircleInvariantForms 1) (p : Polynomial ℂ) :
    cartanCircleOddTensorEquiv (α ⊗ₜ[ℝ] p) = cartanCircleOneInvariantEquiv α • p := by
  change TensorProduct.lid ℝ (Polynomial ℂ)
    (TensorProduct.congr cartanCircleOneInvariantEquiv (LinearEquiv.refl ℝ (Polynomial ℂ))
      (α ⊗ₜ[ℝ] p)) = _
  rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply,TensorProduct.lid_tmul]

abbrev CircleCartanCoefficients := Polynomial ℂ × Polynomial ℂ

/-- The actual Cartan coefficient complex after eliminating the
checked zero higher form degrees. The second entry multiplies θ. -/
def cartanCircleD : CircleCartanCoefficients →ₗ[ℂ] CircleCartanCoefficients where
  toFun p := (-(Polynomial.X*p.2),0)
  map_add' p q := by
    apply Prod.ext
    · change -(Polynomial.X*(p.2+q.2)) = -(Polynomial.X*p.2)+ -(Polynomial.X*q.2)
      rw [mul_add,neg_add]
    · simp
  map_smul' a p := by
    apply Prod.ext
    · change -(Polynomial.X*(a • p.2)) = a • (-(Polynomial.X*p.2))
      rw [mul_smul_comm,smul_neg]
    · simp

theorem cartanCircleD_even_tensor (α : cartanCircleInvariantForms 0) (p : Polynomial ℂ) :
    cartanCircleD (cartanCircleEvenTensorEquiv (α ⊗ₜ[ℝ] p),0) = 0 := by
  apply Prod.ext
  · change -(Polynomial.X*(0:Polynomial ℂ)) = 0
    rw [mul_zero,neg_zero]
  · rfl

/-- The coefficient rule equals the book's actual tensor contraction
−i_X⊗X, not an independently stipulated differential. -/
theorem cartanCircleD_odd_tensor (α : cartanCircleInvariantForms 1) (p : Polynomial ℂ) :
    cartanCircleD (0,cartanCircleOddTensorEquiv (α ⊗ₜ[ℝ] p)) =
      (-cartanCircleEvenTensorEquiv ((cartanCircleContraction α) ⊗ₜ[ℝ] (Polynomial.X*p)),0) := by
  rw [cartanCircleOddTensor_tmul,cartanCircleEvenTensor_tmul]
  apply Prod.ext
  · have h : cartanCircleZeroInvariantEquiv (cartanCircleContraction α) =
        cartanCircleOneInvariantEquiv α := by
      unfold cartanCircleContraction
      exact LinearEquiv.apply_symm_apply _ _
    change -(Polynomial.X*(cartanCircleOneInvariantEquiv α • p)) =
      -(cartanCircleZeroInvariantEquiv (cartanCircleContraction α) • (Polynomial.X*p))
    rw [h,mul_smul_comm]
  · rfl

theorem cartanCircleD_theta :
    cartanCircleD (0,cartanCircleOddTensorEquiv (cartanCircleNormalizedTheta ⊗ₜ[ℝ] (1:Polynomial ℂ))) =
      (-Polynomial.X,0) := by
  rw [cartanCircleD_odd_tensor,cartanCircleEvenTensor_tmul,cartanCircleContraction_theta,
    LinearEquiv.apply_symm_apply,mul_one,one_smul]

theorem cartanCircleD_squared : cartanCircleD.comp cartanCircleD = 0 := by
  apply LinearMap.ext
  intro p
  apply Prod.ext
  · change -(Polynomial.X*(0:Polynomial ℂ)) = 0
    rw [mul_zero,neg_zero]
  · rfl

end CannasHarness.Smooth.Ch30CartanCircle
