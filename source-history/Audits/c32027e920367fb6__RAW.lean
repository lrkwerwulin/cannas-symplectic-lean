import CannasHarness.Chapter26ActualSUNativeLieGroup

/-! Test the literal original group carrier and ordinary matrix group
operations, without assuming a LieGroup structure in the statement. -/

namespace CannasRaw.Ch26ActualSUNativeLieGroup

open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
open CannasHarness.Smooth.Ch26SpecialUnitary
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "K" => ActualSU n
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,Mat)

theorem raw_actual_SU_native_LieGroup (j : n) :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    LieGroup IK ∞ G :=
  actualSU_native_lieGroup j

theorem raw_actual_SU_genuine_smooth_operations (j : n) :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    ContMDiff ((IK).prod IK) IK ∞ (fun p : G × G => p.1*p.2) ∧
    ContMDiff IK IK ∞ (fun g : G => g⁻¹) ∧
    (∀ g h : G, (g*h).val = g.val*h.val) ∧
    (∀ g : G, (g⁻¹).val = g.valᴴ) :=
  ⟨actualSU_native_mul_smooth j, actualSU_native_inv_smooth j,
   actualSU_mul_matrix, actualSU_inv_matrix⟩

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {J : ModelWithCorners ℝ E H}

theorem raw_actual_SU_ambient_readout_and_corestriction (j : n) (f : N → G) :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    ContMDiff J IK ∞ f ↔ ContMDiff J IM ∞ (fun x => (f x).val) :=
  actualSU_contMDiff_iff_matrix_inclusion j

#print axioms raw_actual_SU_native_LieGroup
#print axioms raw_actual_SU_genuine_smooth_operations
#print axioms raw_actual_SU_ambient_readout_and_corestriction

end
end CannasRaw.Ch26ActualSUNativeLieGroup
