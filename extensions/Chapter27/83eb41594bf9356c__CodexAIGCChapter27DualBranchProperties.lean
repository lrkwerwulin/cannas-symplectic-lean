import CannasHarness.CodexAIGCChapter27DualChosenBranch

set_option autoImplicit false
set_option maxSynthPendingDepth 4
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 400000
namespace CannasHarness.Smooth.Ch27DualBranchProperties
open Ch27SymmetricDualForms Ch27DualJordanProduct Ch27DualJordanBounded
open Ch27ChosenSquareBranch Ch27DualSquarePullback Ch27DualChosenBranch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)
variable (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x)

theorem center_mem_target : center D hD ∈ (dualBranch D hD).target :=
  branch_mem_target (V := SF) (q D hD) (center D hD) (jordan_unit_left D hD) (jordan_unit_right D hD)

theorem dualOp_center : dualOp D hD (center D hD) = ContinuousLinearMap.id ℝ V := by
  unfold dualOp dualBranch
  rw [branch_symm_center (V := SF)]
  exact formOp_center D hD

theorem dualOp_pullback (A : SF) (hA : A ∈ (dualBranch D hD).target) (x y : V) :
    (A : Form V) x y = D (dualOp D hD A x) (dualOp D hD A y) := by
  apply formOp_pullback
  exact branch_root_spec (V := SF) (q D hD) (center D hD) (jordan_unit_left D hD)
    (jordan_unit_right D hD) A hA

theorem dualOp_norm_sub_le (A B : SF)
    (hA : A ∈ (dualBranch D hD).target) (hB : B ∈ (dualBranch D hD).target) :
    ‖dualOp D hD A - dualOp D hD B‖ ≤ ‖(D.symm : Dual V →L[ℝ] V)‖ * ‖A - B‖ := by
  exact (formOp_norm_sub_le D ((dualBranch D hD).symm A) ((dualBranch D hD).symm B)).trans
    (mul_le_mul_of_nonneg_left (branch_norm_sub_le (V := SF) (q D hD) (center D hD)
      (jordan_unit_left D hD) (jordan_unit_right D hD) A B hA hB) (norm_nonneg _))

end CannasHarness.Smooth.Ch27DualBranchProperties
