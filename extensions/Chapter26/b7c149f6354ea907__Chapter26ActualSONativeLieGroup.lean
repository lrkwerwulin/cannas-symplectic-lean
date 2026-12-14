import CannasHarness.Chapter26ActualSOEmbeddingSmoothCriterion
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! The genuine determinant-one SO real matrix group is a Mathlib smooth
Lie group for the translated Cayley atlas: matrix multiplication is
bilinear and the true inverse is the real transpose. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Set Function Matrix
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSOTranslatedCayleyAtlas actualSOTranslatedCayleyManifold

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => ActualSO n
local notation "S" => ActualSkew n
local notation "Mat" => Matrix n n ℝ
local notation "IS" => 𝓘(ℝ,S)
local notation "IM" => 𝓘(ℝ,Mat)

theorem actualSO_mul_matrix (g h : G) : (g*h).val = g.val*h.val := rfl

theorem actualSO_inv_matrix (g : G) : (g⁻¹).val = g.valᵀ := rfl

theorem actualSO_native_mul_smooth :
    ContMDiff ((IS).prod IS) IS ∞ (fun p : G × G => p.1*p.2) := by
  apply actualSO_smooth_of_matrix_inclusion
  have ha : ContMDiff ((IS).prod IS) IM ∞ (fun p : G × G => p.1.val) :=
    actualSO_matrix_inclusion_smooth.comp contMDiff_fst
  have hb : ContMDiff ((IS).prod IS) IM ∞ (fun p : G × G => p.2.val) :=
    actualSO_matrix_inclusion_smooth.comp contMDiff_snd
  have hm : ContMDiff 𝓘(ℝ,Mat × Mat) IM ∞ (fun p : Mat × Mat => p.1*p.2) :=
    contDiff_mul.contMDiff
  exact hm.comp (ha.prodMk_space hb)

theorem actualSO_native_inv_smooth :
    ContMDiff IS IS ∞ (fun q : G => q⁻¹) := by
  apply actualSO_smooth_of_matrix_inclusion
  have ht : ContMDiff IM IM ∞ (fun A : Mat => Aᵀ) :=
    (soTransposeContinuousLinear n).contDiff.contMDiff
  exact ht.comp actualSO_matrix_inclusion_smooth

/-- Fully native LieGroup on the original real matrix carrier and real
skew Cayley model. Tangent bracket identification is separate. -/
theorem actualSO_native_lieGroup : LieGroup IS ∞ G where
  toIsManifold := actualSOTranslatedCayleyManifold n
  contMDiff_mul := actualSO_native_mul_smooth
  contMDiff_inv := actualSO_native_inv_smooth

#print axioms actualSO_native_mul_smooth
#print axioms actualSO_native_inv_smooth
#print axioms actualSO_native_lieGroup

end
end CannasHarness.Smooth.Ch26Orthogonal
