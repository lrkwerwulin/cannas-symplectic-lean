import CannasHarness.CodexAIGCChapter27DualSquarePullback
import CannasHarness.CodexAIGCChapter27ChosenSquareBranch

set_option autoImplicit false
set_option maxSynthPendingDepth 4
namespace CannasHarness.Smooth.Ch27DualChosenBranch
open Ch27SymmetricDualForms Ch27DualJordanProduct Ch27DualJordanBounded
open Ch27DualSquarePullback Ch27ChosenSquareBranch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

noncomputable def center (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x) : SF :=
  ⟨(D : Form V), center_mem D hD⟩

/-- The actual selected square branch on the complete symmetric forms. -/
noncomputable def dualBranch (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x) :
    OpenPartialHomeomorph SF SF :=
  branch (q D hD) (center D hD) (jordan_unit_left D hD) (jordan_unit_right D hD)

noncomputable def dualOp (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x) (A : SF) :
    V →L[ℝ] V := formOp D ((dualBranch D hD).symm A)

end CannasHarness.Smooth.Ch27DualChosenBranch
