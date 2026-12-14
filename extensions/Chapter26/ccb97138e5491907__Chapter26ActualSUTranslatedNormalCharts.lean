import CannasHarness.Chapter26ActualSUIdentityNormalChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Translate the genuine corrected identity chart by the actual
matrix left multiplications in the original special unitary group. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Set Function Matrix
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "K" => ActualSU n

def suLeftMulHomeo (g : G) : G ≃ₜ G where
  toFun Q := g * Q
  invFun Q := g⁻¹ * Q
  left_inv Q := by simp
  right_inv Q := by simp
  continuous_toFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun Q : G => g.val * Q.val)
    exact continuous_const.mul continuous_subtype_val
  continuous_invFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun Q : G => (g⁻¹).val * Q.val)
    exact continuous_const.mul continuous_subtype_val

def suTranslatedNormalChart (j : n) (g : G) : OpenPartialHomeomorph G K :=
  (suLeftMulHomeo g).symm.toOpenPartialHomeomorph.trans (actualSUIdentityNormalChart j)

theorem suTranslatedNormalChart_apply (j : n) (g Q : G) :
    suTranslatedNormalChart j g Q = actualSUIdentityNormalChart j (g⁻¹ * Q) := rfl

theorem suTranslatedNormalChart_symm_apply (j : n) (g : G) (X : K) :
    (suTranslatedNormalChart j g).symm X = g * (actualSUIdentityNormalChart j).symm X := rfl

theorem suTranslatedNormalChart_source (j : n) (g Q : G) :
    Q ∈ (suTranslatedNormalChart j g).source ↔ g⁻¹ * Q ∈ (actualSUIdentityNormalChart j).source := by
  simp [suTranslatedNormalChart,suLeftMulHomeo]

theorem suTranslatedNormalChart_target (j : n) (g : G) :
    (suTranslatedNormalChart j g).target = (actualSUIdentityNormalChart j).target := by
  simp [suTranslatedNormalChart]

theorem suTranslatedNormalChart_center (j : n) (g : G) :
    g ∈ (suTranslatedNormalChart j g).source ∧ suTranslatedNormalChart j g g = 0 := by
  rw [suTranslatedNormalChart_source, suTranslatedNormalChart_apply, inv_mul_cancel]
  exact actualSUIdentityNormalChart_one j

theorem suTranslatedNormalChart_zero (j : n) (g : G) :
    (suTranslatedNormalChart j g).symm 0 = g := by
  rw [← (suTranslatedNormalChart_center j g).2]
  exact (suTranslatedNormalChart j g).left_inv (suTranslatedNormalChart_center j g).1

theorem suTranslatedNormalChart_source_positive (j : n) (g Q : G)
    (h : Q ∈ (suTranslatedNormalChart j g).source) : 0 < (g⁻¹ * Q).val.det.re :=
  actualSUIdentityNormalChart_positive j ((suTranslatedNormalChart_source j g Q).mp h)

@[implicit_reducible]
def actualSUTranslatedNormalAtlas (j : n) : ChartedSpace K G where
  atlas := Set.range (suTranslatedNormalChart j)
  chartAt := suTranslatedNormalChart j
  mem_chart_source := fun g => (suTranslatedNormalChart_center j g).1
  chart_mem_atlas := Set.mem_range_self

#print axioms suLeftMulHomeo
#print axioms suTranslatedNormalChart
#print axioms suTranslatedNormalChart_center
#print axioms suTranslatedNormalChart_source_positive
#print axioms actualSUTranslatedNormalAtlas

end
end CannasHarness.Smooth.Ch26SpecialUnitary
