import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27SymmetricDualForms

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Dual := V →L[ℝ] ℝ
abbrev Form := V →L[ℝ] Dual V

/-- Genuine bounded symmetric bilinear forms in the iterated operator norm. -/
def symmetricForms : Submodule ℝ (Form V) where
  carrier := {S | S.flip = S}
  zero_mem' := ContinuousLinearMap.flip_zero
  add_mem' := by
    intro S T hS hT
    change (S + T).flip = S + T
    change S.flip = S at hS
    change T.flip = T at hT
    rw [ContinuousLinearMap.flip_add, hS, hT]
  smul_mem' := by
    intro r S hS
    change (r • S).flip = r • S
    change S.flip = S at hS
    rw [ContinuousLinearMap.flip_smul, hS]

theorem isClosed_symm : IsClosed (symmetricForms V : Set (Form V)) := by
  let flipIso := ContinuousLinearMap.flipₗᵢ' V V ℝ (RingHom.id ℝ) (RingHom.id ℝ)
  exact isClosed_eq flipIso.continuous continuous_id

instance complete_symm : CompleteSpace (symmetricForms V) :=
  (isClosed_symm V).completeSpace_coe

theorem symmetric_apply (S : symmetricForms V) (x y : V) :
    (S : Form V) x y = (S : Form V) y x := by
  exact congrArg (fun T : Form V ↦ T y x) S.property

/-- Inverting a symmetric form as a map to the continuous dual is symmetric
with respect to the actual evaluation pairing, without a Riesz map. -/
theorem symmetric_inverse_pairing
    (D : V ≃L[ℝ] Dual V)
    (hD : ∀ x y, D x y = D y x) (α β : Dual V) :
    α (D.symm β) = β (D.symm α) := by
  simpa only [D.apply_symm_apply] using hD (D.symm α) (D.symm β)

end CannasHarness.Smooth.Ch27SymmetricDualForms
