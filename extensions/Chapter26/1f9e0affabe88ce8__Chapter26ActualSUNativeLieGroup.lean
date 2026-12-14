import CannasHarness.Chapter26ActualSUEmbeddingSmoothCriterion
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! The actual SU(n) group is a native smooth Lie group for its translated
normal atlas: original multiplication is ambient matrix multiplication
and original inversion is conjugate transpose, a real-linear map. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "K" => ActualSU n
local notation "Mat" => Matrix n n ℂ
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,Mat)

theorem actualSU_mul_matrix (g h : G) : (g*h).val = g.val*h.val := rfl

theorem actualSU_inv_matrix (g : G) : (g⁻¹).val = g.valᴴ := rfl

theorem actualSU_native_mul_smooth (j : n) :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    ContMDiff ((IK).prod IK) IK ∞ (fun p : G × G => p.1*p.2) := by
  letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
  apply actualSU_smooth_of_matrix_inclusion j
  have ha : ContMDiff ((IK).prod IK) IM ∞ (fun p : G × G => p.1.val) :=
    (actualSU_matrix_inclusion_smooth j).comp contMDiff_fst
  have hb : ContMDiff ((IK).prod IK) IM ∞ (fun p : G × G => p.2.val) :=
    (actualSU_matrix_inclusion_smooth j).comp contMDiff_snd
  have hm : ContMDiff 𝓘(ℝ,Mat × Mat) IM ∞ (fun p : Mat × Mat => p.1*p.2) :=
    contDiff_mul.contMDiff
  exact hm.comp (ha.prodMk_space hb)

theorem actualSU_native_inv_smooth (j : n) :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    ContMDiff IK IK ∞ (fun q : G => q⁻¹) := by
  letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
  apply actualSU_smooth_of_matrix_inclusion j
  have hA : ContMDiff IM IM ∞ (fun A : Mat => Aᴴ) :=
    (suRealAdjointCLM (n:=n)).contDiff.contMDiff
  exact hA.comp (actualSU_matrix_inclusion_smooth j)

theorem actualSU_native_lieGroup (j : n) :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    LieGroup IK ∞ G := by
  letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
  exact { toIsManifold := actualSUTranslatedNormalManifold j
          contMDiff_mul := actualSU_native_mul_smooth j
          contMDiff_inv := actualSU_native_inv_smooth j }

#print axioms actualSU_native_mul_smooth
#print axioms actualSU_native_inv_smooth
#print axioms actualSU_native_lieGroup

end
end CannasHarness.Smooth.Ch26SpecialUnitary
