import CannasHarness.Chapter26ActualSOCorrectedSemisimpleFactor

/-! Independent statement check on the literal original SO group and
the genuine Mathlib intrinsic Lie algebra, expanding the bracket span. -/

open CannasHarness.Smooth.Ch26Orthogonal
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSOTranslatedCayleyAtlas actualSOTranslatedCayleyManifold
  actualSO_native_lieGroup actualSkew_complete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "SO" n => (Matrix.specialOrthogonalGroup n ℝ)
local notation "IS" n => 𝓘(ℝ,ActualSkew n)
local notation "𝔰" n => GroupLieAlgebra (IS n) (SO n)

local instance : LieGroup (IS n) (minSmoothness ℝ 3) (SO n) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem raw_actual_SO_intrinsic_perfect (hd : 2 < Fintype.card n) :
    Submodule.span ℝ (Set.range fun ab : (𝔰 n) × (𝔰 n) =>
      (⁅ab.1, ab.2⁆ : 𝔰 n)) = ⊤ :=
  actualSO_intrinsic_perfect hd

theorem raw_actual_SO_corrected_compact_perfect (hd : 2 < Fintype.card n) :
    CompactSpace (SO n) ∧ LieGroup (IS n) ∞ (SO n) ∧
      Submodule.span ℝ (Set.range fun ab : (𝔰 n) × (𝔰 n) =>
        (⁅ab.1, ab.2⁆ : 𝔰 n)) = ⊤ :=
  actualSO_corrected_semisimple_factor hd

theorem raw_actual_SO_three_first_corrected_size :
    CompactSpace (SO (Fin 3)) ∧ LieGroup (IS (Fin 3)) ∞ (SO (Fin 3)) ∧
      Submodule.span ℝ (Set.range fun ab : (𝔰 (Fin 3)) × (𝔰 (Fin 3)) =>
        (⁅ab.1, ab.2⁆ : 𝔰 (Fin 3))) = ⊤ :=
  raw_actual_SO_corrected_compact_perfect (n := Fin 3) (by decide)

#print axioms raw_actual_SO_intrinsic_perfect
#print axioms raw_actual_SO_corrected_compact_perfect
#print axioms raw_actual_SO_three_first_corrected_size
