import CannasHarness.CodexAIGCChapter27DualBranchProperties
import CannasHarness.CodexAIGCChapter27AveragedNormalForm

set_option autoImplicit false
set_option maxSynthPendingDepth 4
namespace CannasHarness.Smooth.Ch27AveragedOperator
open Ch27SymmetricDualForms Ch27AveragedNormalForm Ch27DualChosenBranch Ch27DualBranchProperties
variable {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)
variable (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x)

noncomputable def coefficient (H : E × V → SF) (x : E × V) : V →L[ℝ] V :=
  dualOp D hD (normalAverage H x.1 x.2)

theorem coefficient_center (H : E × V → SF) (u : E)
    (hc : normalAverage H u 0 = center D hD) :
    coefficient D hD H (u, 0) = ContinuousLinearMap.id ℝ V := by
  change dualOp D hD (normalAverage H u 0) = _
  rw [hc, dualOp_center]

theorem coefficient_pairing (H : E × V → SF) (x : E × V)
    (hx : normalAverage H x.1 x.2 ∈ (dualBranch D hD).target) :
    (normalAverage H x.1 x.2 : Form V) x.2 x.2 =
      D (coefficient D hD H x x.2) (coefficient D hD H x x.2) :=
  dualOp_pullback D hD (normalAverage H x.1 x.2) hx x.2 x.2

theorem coefficient_norm_sub_le (H : E × V → SF) (x y : E × V)
    (hx : normalAverage H x.1 x.2 ∈ (dualBranch D hD).target)
    (hy : normalAverage H y.1 y.2 ∈ (dualBranch D hD).target) :
    ‖coefficient D hD H x - coefficient D hD H y‖ ≤
      ‖(D.symm : Dual V →L[ℝ] V)‖ * ‖normalAverage H x.1 x.2 - normalAverage H y.1 y.2‖ :=
  dualOp_norm_sub_le D hD (normalAverage H x.1 x.2) (normalAverage H y.1 y.2) hx hy

end CannasHarness.Smooth.Ch27AveragedOperator
