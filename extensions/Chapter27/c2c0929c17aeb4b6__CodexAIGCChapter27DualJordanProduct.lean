import CannasHarness.CodexAIGCChapter27SymmetricDualForms

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27DualJordanProduct
open Ch27SymmetricDualForms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- Compose the two genuine dual-valued forms through the inverse of a fixed
symmetric central form. -/
noncomputable def mixed (D : V ≃L[ℝ] Dual V) (S T : Form V) : Form V :=
  (S.comp (D.symm : Dual V →L[ℝ] V)).comp T

theorem mixed_exchange (D : V ≃L[ℝ] Dual V)
    (hD : ∀ x y, D x y = D y x) (S T : SF) (x y : V) :
    mixed D S T x y = mixed D T S y x := by
  change (S : Form V) (D.symm ((T : Form V) x)) y =
    (T : Form V) (D.symm ((S : Form V) y)) x
  calc
    _ = (S : Form V) y (D.symm ((T : Form V) x)) :=
      symmetric_apply V S _ _
    _ = (T : Form V) x (D.symm ((S : Form V) y)) :=
      symmetric_inverse_pairing V D hD _ _
    _ = _ := symmetric_apply V T _ _

noncomputable def jordan (D : V ≃L[ℝ] Dual V)
    (hD : ∀ x y, D x y = D y x) (S T : SF) : SF :=
  ⟨(2⁻¹ : ℝ) • (mixed D S T + mixed D T S), by
    change ((2⁻¹ : ℝ) • (mixed D S T + mixed D T S)).flip =
      (2⁻¹ : ℝ) • (mixed D S T + mixed D T S)
    ext x y
    change (2⁻¹ : ℝ) * (mixed D S T y x + mixed D T S y x) =
      (2⁻¹ : ℝ) * (mixed D S T x y + mixed D T S x y)
    rw [mixed_exchange D hD S T y x, mixed_exchange D hD T S y x, add_comm]⟩

theorem jordan_eval (D : V ≃L[ℝ] Dual V)
    (hD : ∀ x y, D x y = D y x) (S T : SF) (x y : V) :
    (jordan D hD S T : Form V) x y =
      (2⁻¹ : ℝ) * ((S : Form V) (D.symm ((T : Form V) x)) y +
        (T : Form V) (D.symm ((S : Form V) x)) y) := rfl

theorem center_mem (D : V ≃L[ℝ] Dual V)
    (hD : ∀ x y, D x y = D y x) :
    (D : Form V) ∈ symmetricForms V := by
  change (D : Form V).flip = (D : Form V)
  ext x y
  exact hD y x

theorem jordan_unit_left (D : V ≃L[ℝ] Dual V)
    (hD : ∀ x y, D x y = D y x) (S : SF) :
    jordan D hD ⟨(D : Form V), center_mem D hD⟩ S = S := by
  apply Subtype.ext
  ext x y
  rw [jordan_eval]
  change (2⁻¹ : ℝ) * (D (D.symm ((S : Form V) x)) y +
      (S : Form V) (D.symm (D x)) y) = (S : Form V) x y
  rw [D.apply_symm_apply, D.symm_apply_apply]
  ring

theorem jordan_unit_right (D : V ≃L[ℝ] Dual V)
    (hD : ∀ x y, D x y = D y x) (S : SF) :
    jordan D hD S ⟨(D : Form V), center_mem D hD⟩ = S := by
  apply Subtype.ext
  ext x y
  rw [jordan_eval]
  change (2⁻¹ : ℝ) * ((S : Form V) (D.symm (D x)) y +
      D (D.symm ((S : Form V) x)) y) = (S : Form V) x y
  rw [D.apply_symm_apply, D.symm_apply_apply]
  ring

end CannasHarness.Smooth.Ch27DualJordanProduct
