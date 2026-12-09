import CannasHarness.CodexAIGCChapter27DualJordanProduct
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Operator.NormedSpace

set_option autoImplicit false
set_option maxSynthPendingDepth 4
namespace CannasHarness.Smooth.Ch27DualJordanBounded
open Ch27SymmetricDualForms Ch27DualJordanProduct

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

theorem mixed_norm_bound (D : V ≃L[ℝ] Dual V) (S T : Form V) :
    ‖mixed D S T‖ ≤ ‖S‖ * ‖(D.symm : Dual V →L[ℝ] V)‖ * ‖T‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

theorem jordan_bounded (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x) :
    IsBoundedBilinearMap ℝ (fun p : SF × SF ↦ jordan D hD p.1 p.2) where
  add_left S T U := by
    apply Subtype.ext
    ext x y
    simp only [jordan_eval, Submodule.coe_add, add_apply, map_add]
    ring
  smul_left r S T := by
    apply Subtype.ext
    ext x y
    simp only [jordan_eval, Submodule.coe_smul, smul_apply, map_smul,
      smul_eq_mul]
    ring
  add_right S T U := by
    apply Subtype.ext
    ext x y
    simp only [jordan_eval, Submodule.coe_add, add_apply, map_add]
    ring
  smul_right r S T := by
    apply Subtype.ext
    ext x y
    simp only [jordan_eval, Submodule.coe_smul, smul_apply, map_smul,
      smul_eq_mul]
    ring
  bound := by
    let K : Dual V →L[ℝ] V := D.symm
    refine ⟨‖K‖ + 1, by positivity, ?_⟩
    intro S T
    change ‖(2⁻¹ : ℝ) • (mixed D (S : Form V) (T : Form V) +
        mixed D (T : Form V) (S : Form V))‖ ≤ (‖K‖ + 1) * ‖(S : Form V)‖ * ‖(T : Form V)‖
    rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num)]
    calc
      _ ≤ (2⁻¹ : ℝ) * (‖(S : Form V)‖ * ‖K‖ * ‖(T : Form V)‖ +
        ‖(T : Form V)‖ * ‖K‖ * ‖(S : Form V)‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (mixed_norm_bound D _ _) (mixed_norm_bound D _ _))) (by norm_num)
      _ = ‖K‖ * ‖(S : Form V)‖ * ‖(T : Form V)‖ := by ring
      _ ≤ _ := by gcongr; linarith

/-- The symmetric real bilinear forms carry this actual continuous bilinear
operation in operator norm, for the specified inverse center. -/
noncomputable def q (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x) :
    SF →L[ℝ] SF →L[ℝ] SF := (jordan_bounded D hD).toContinuousLinearMap

end CannasHarness.Smooth.Ch27DualJordanBounded
