import CannasHarness.Chapter26ActualUNativeLieGroup
import CannasHarness.Chapter26ActualUCompact

namespace CannasHarness.Smooth.Ch26FullUnitary.RAWLieGroup

open Matrix
open scoped Matrix.Norms.Operator ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)

attribute [local instance] actualUTranslatedNormalAtlas

theorem literal_native_actual_unitary_group :
    CompactSpace G ∧ @LieGroup ℝ _ K _ K _ _ IK ∞ G _ _ (actualUTranslatedNormalAtlas n) :=
  ⟨actualU_group_compactSpace,actualU_native_lieGroup⟩

theorem literal_actual_matrix_operations (g h : G) :
    (g*h).val = g.val*h.val ∧ (g⁻¹).val = g.valᴴ := ⟨rfl,rfl⟩

theorem literal_translated_atlas :
    letI : ChartedSpace K G := actualUTranslatedNormalAtlas n
    ∀ g : G, chartAt K g g = 0 ∧ ∀ x : G,
      chartAt K g x = actualUIdentityNormalChart (g⁻¹*x) :=
  fun g => ⟨(uTranslatedNormalChart_center g).2,uTranslatedNormalChart_apply g⟩

#print axioms literal_native_actual_unitary_group
#print axioms literal_actual_matrix_operations
#print axioms literal_translated_atlas

end
end CannasHarness.Smooth.Ch26FullUnitary.RAWLieGroup
