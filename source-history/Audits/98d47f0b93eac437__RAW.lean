import CannasHarness.Chapter26ActualSONativeLieGroup

open Matrix
open CannasHarness.Smooth.Ch26Orthogonal
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => (Matrix.specialOrthogonalGroup n ℝ)
local notation "S" => ActualSkew n
local notation "M" => Matrix n n ℝ
local notation "IS" => 𝓘(ℝ,S)
local notation "IM" => 𝓘(ℝ,M)

theorem raw_actual_SO_lieGroup :
    letI : ChartedSpace S G := actualSOTranslatedCayleyAtlas n
    LieGroup IS ∞ G :=
  actualSO_native_lieGroup

theorem raw_actual_SO_native_matrix_operations_smooth :
    letI : ChartedSpace S G := actualSOTranslatedCayleyAtlas n
    ContMDiff ((IS).prod IS) IS ∞ (fun p : G × G => p.1*p.2) ∧
      ContMDiff IS IS ∞ (fun p : G => p⁻¹) ∧
      (∀ p q : G, (p*q).val = p.val*q.val) ∧ (∀ p : G, (p⁻¹).val = p.valᵀ) :=
  ⟨actualSO_native_mul_smooth,actualSO_native_inv_smooth,actualSO_mul_matrix,actualSO_inv_matrix⟩

theorem raw_actual_SO_ambient_smooth_criterion
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (J : ModelWithCorners ℝ E H) (f : N → G) :
    letI : ChartedSpace S G := actualSOTranslatedCayleyAtlas n
    ContMDiff J IS ∞ f ↔ ContMDiff J IM ∞ (fun x => (f x).val) :=
  actualSO_contMDiff_iff_matrix_inclusion

#print axioms raw_actual_SO_lieGroup
#print axioms raw_actual_SO_native_matrix_operations_smooth
#print axioms raw_actual_SO_ambient_smooth_criterion
