import CannasHarness.Chapter26ActualUIdentityNormalChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Translate the genuine full-U identity chart by actual left
multiplications. The atlas retains the literal inherited topology. -/

namespace CannasHarness.Smooth.Ch26FullUnitary

open Set Function Matrix
open scoped Matrix.Norms.Operator ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n

def uLeftMulHomeo (g : G) : G ≃ₜ G where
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

def uTranslatedNormalChart (g : G) : OpenPartialHomeomorph G K :=
  (uLeftMulHomeo g).symm.toOpenPartialHomeomorph.trans actualUIdentityNormalChart

theorem uTranslatedNormalChart_apply (g Q : G) :
    uTranslatedNormalChart g Q = actualUIdentityNormalChart (g⁻¹ * Q) := rfl

theorem uTranslatedNormalChart_symm_apply (g : G) (X : K) :
    (uTranslatedNormalChart g).symm X = g * actualUIdentityNormalChart.symm X := rfl

theorem uTranslatedNormalChart_source (g Q : G) :
    Q ∈ (uTranslatedNormalChart g).source ↔ g⁻¹ * Q ∈ actualUIdentityNormalChart.source := by
  simp [uTranslatedNormalChart,uLeftMulHomeo]

theorem uTranslatedNormalChart_target (g : G) :
    (uTranslatedNormalChart g).target = actualUIdentityNormalChart.target := by
  simp [uTranslatedNormalChart]

theorem uTranslatedNormalChart_center (g : G) :
    g ∈ (uTranslatedNormalChart g).source ∧ uTranslatedNormalChart g g = 0 := by
  rw [uTranslatedNormalChart_source,uTranslatedNormalChart_apply,inv_mul_cancel]
  exact actualUIdentityNormalChart_one

theorem uTranslatedNormalChart_zero (g : G) :
    (uTranslatedNormalChart g).symm 0 = g := by
  rw [← (uTranslatedNormalChart_center g).2]
  exact (uTranslatedNormalChart g).left_inv (uTranslatedNormalChart_center g).1

@[implicit_reducible]
def actualUTranslatedNormalAtlas (n : Type*) [Fintype n] [DecidableEq n] :
    ChartedSpace (↥(uSkewModel n)) (Matrix.unitaryGroup n ℂ) where
  atlas := Set.range uTranslatedNormalChart
  chartAt := uTranslatedNormalChart
  mem_chart_source := fun g => (uTranslatedNormalChart_center g).1
  chart_mem_atlas := Set.mem_range_self

def uNormalOverlapExtension (g h : G) (X : K) : K :=
  uIdentityForwardExtension ((h⁻¹*g).val * (actualUIdentityNormalChart.symm X).val)

theorem uNormalOverlap_actual (g h : G) (X : K) :
    ((uTranslatedNormalChart g).symm.trans (uTranslatedNormalChart h)) X =
      uNormalOverlapExtension g h X := by
  rw [OpenPartialHomeomorph.trans_apply,uTranslatedNormalChart_apply,
    actualUIdentityNormalChart_eq_extension,uTranslatedNormalChart_symm_apply,← mul_assoc]
  rfl

theorem uNormalOverlap_contDiffOn (g h : G) :
    ContDiffOn ℝ ∞ ((uTranslatedNormalChart g).symm.trans (uTranslatedNormalChart h))
      ((uTranslatedNormalChart g).symm.trans (uTranslatedNormalChart h)).source := by
  let e := (uTranslatedNormalChart g).symm.trans (uTranslatedNormalChart h)
  have hs : ContDiffOn ℝ ∞ (uNormalOverlapExtension g h) e.source := by
    intro X hX
    change X ∈ ((uTranslatedNormalChart g).symm.trans (uTranslatedNormalChart h)).source at hX
    rw [OpenPartialHomeomorph.trans_source] at hX
    have hT : X ∈ actualUIdentityNormalChart.target :=
      uTranslatedNormalChart_target g ▸ hX.1
    have hC := actualUIdentityNormalChart_inverse_contDiffOn.contDiffAt
      (actualUIdentityNormalChart.open_target.mem_nhds hT)
    exact (uIdentityForwardExtension_smooth.contDiffAt.comp X
        (contDiffAt_const.mul hC)).contDiffWithinAt
  exact hs.congr (fun X _ => uNormalOverlap_actual g h X)

theorem uTranslatedNormalChart_inverse_contDiffAt (g : G) (X : K)
    (hX : X ∈ (uTranslatedNormalChart g).target) :
    ContDiffAt ℝ ∞ (fun Y : K => ((uTranslatedNormalChart g).symm Y).val) X := by
  rw [uTranslatedNormalChart_target] at hX
  have hC := actualUIdentityNormalChart_inverse_contDiffOn.contDiffAt
    (actualUIdentityNormalChart.open_target.mem_nhds hX)
  change ContDiffAt ℝ ∞ (fun Y : K => g.val * (actualUIdentityNormalChart.symm Y).val) X
  exact contDiffAt_const.mul hC

attribute [local instance] actualUTranslatedNormalAtlas

theorem actualUTranslatedNormalManifold : IsManifold 𝓘(ℝ,K) ∞ G := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ Set.range uTranslatedNormalChart at he
  change e' ∈ Set.range uTranslatedNormalChart at he'
  obtain ⟨g,rfl⟩ := he
  obtain ⟨h,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    Set.preimage_id,Set.range_id,Set.inter_univ] using uNormalOverlap_contDiffOn g h

#print axioms actualUTranslatedNormalAtlas
#print axioms uNormalOverlap_actual
#print axioms uNormalOverlap_contDiffOn
#print axioms actualUTranslatedNormalManifold

end
end CannasHarness.Smooth.Ch26FullUnitary
