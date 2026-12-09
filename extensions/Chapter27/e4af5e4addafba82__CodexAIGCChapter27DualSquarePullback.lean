import CannasHarness.CodexAIGCChapter27DualJordanBounded

set_option autoImplicit false
set_option maxSynthPendingDepth 4
namespace CannasHarness.Smooth.Ch27DualSquarePullback
open Ch27SymmetricDualForms Ch27DualJordanProduct Ch27DualJordanBounded

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- Actual normalized endomorphism associated to one root form. -/
noncomputable def formOp (D : V ≃L[ℝ] Dual V) (S : SF) : V →L[ℝ] V :=
  (D.symm : Dual V →L[ℝ] V).comp (S : Form V)

theorem formOp_center (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x) :
    formOp D ⟨(D : Form V), center_mem D hD⟩ = ContinuousLinearMap.id ℝ V := by
  ext x
  exact D.symm_apply_apply x

theorem formOp_norm_sub_le (D : V ≃L[ℝ] Dual V) (S T : SF) :
    ‖formOp D S - formOp D T‖ ≤ ‖(D.symm : Dual V →L[ℝ] V)‖ * ‖S - T‖ := by
  unfold formOp
  rw [← ContinuousLinearMap.comp_sub]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem formOp_pullback (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x)
    (S A : SF) (h : q D hD S S = A) (x y : V) :
    (A : Form V) x y = D (formOp D S x) (formOp D S y) := by
  have hS : (2⁻¹ : ℝ) * ((S : Form V) (D.symm ((S : Form V) x)) y +
      (S : Form V) (D.symm ((S : Form V) x)) y) = (A : Form V) x y :=
    congrArg (fun T : SF ↦ (T : Form V) x y) h
  have hh (a : ℝ) : (2⁻¹ : ℝ) * (a + a) = a := by ring
  rw [hh] at hS
  calc
    _ = (S : Form V) (D.symm ((S : Form V) x)) y := hS.symm
    _ = (S : Form V) y (D.symm ((S : Form V) x)) := symmetric_apply V S _ _
    _ = (S : Form V) x (D.symm ((S : Form V) y)) := symmetric_inverse_pairing V D hD _ _
    _ = D (formOp D S x) (formOp D S y) := by
      change _ = D (D.symm ((S : Form V) x)) (D.symm ((S : Form V) y))
      rw [D.apply_symm_apply]

end CannasHarness.Smooth.Ch27DualSquarePullback
