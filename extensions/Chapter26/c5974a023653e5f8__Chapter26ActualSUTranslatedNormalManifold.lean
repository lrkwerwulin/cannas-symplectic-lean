import CannasHarness.Chapter26ActualSUTranslatedNormalCharts
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The change of coordinates is the actual smooth identity forward
extension on the ambient argument h⁻¹g times the genuine identity inverse.
Thus the original translated atlas is C∞, with no assumed group atlas. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Set Function Matrix
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "K" => ActualSU n

def suNormalOverlapExtension (j : n) (g h : G) (X : K) : K :=
  suIdentityChartForwardExtension j ((h⁻¹*g).val * ((actualSUIdentityNormalChart j).symm X).val)

theorem suNormalOverlap_actual (j : n) (g h : G) (X : K)
    (hx : X ∈ ((suTranslatedNormalChart j g).symm.trans (suTranslatedNormalChart j h)).source) :
    ((suTranslatedNormalChart j g).symm.trans (suTranslatedNormalChart j h)) X =
      suNormalOverlapExtension j g h X := by
  rw [OpenPartialHomeomorph.trans_source] at hx
  have hh := (suTranslatedNormalChart_source j h _).mp hx.2
  rw [OpenPartialHomeomorph.trans_apply,suTranslatedNormalChart_apply,
    actualSUIdentityNormalChart_eq_extension j _ hh,
    suTranslatedNormalChart_symm_apply,← mul_assoc]
  rfl

theorem suNormalOverlap_contDiffOn (j : n) (g h : G) :
    ContDiffOn ℝ ∞ ((suTranslatedNormalChart j g).symm.trans (suTranslatedNormalChart j h))
      ((suTranslatedNormalChart j g).symm.trans (suTranslatedNormalChart j h)).source := by
  let e := (suTranslatedNormalChart j g).symm.trans (suTranslatedNormalChart j h)
  have hs : ContDiffOn ℝ ∞ (suNormalOverlapExtension j g h) e.source := by
    intro X hX
    have hX' := hX
    change X ∈ ((suTranslatedNormalChart j g).symm.trans (suTranslatedNormalChart j h)).source at hX'
    rw [OpenPartialHomeomorph.trans_source] at hX'
    have hT : X ∈ (actualSUIdentityNormalChart j).target :=
      suTranslatedNormalChart_target j g ▸ hX'.1
    have hC := (actualSUIdentityNormalChart_inverse_contDiffOn j).contDiffAt
      ((actualSUIdentityNormalChart j).open_target.mem_nhds hT)
    exact ((suIdentityChartForwardExtension_contDiff j).contDiffAt.comp X
        (contDiffAt_const.mul hC)).contDiffWithinAt
  exact hs.congr (fun X hx => suNormalOverlap_actual j g h X hx)

/-- The translated inverse remains smooth into the actual ambient matrices
at every point of its exact chart target. -/
theorem suTranslatedNormalChart_inverse_contDiffAt (j : n) (g : G) (X : K)
    (hX : X ∈ (suTranslatedNormalChart j g).target) :
    ContDiffAt ℝ ∞ (fun Y : K => ((suTranslatedNormalChart j g).symm Y).val) X := by
  rw [suTranslatedNormalChart_target] at hX
  have hC := (actualSUIdentityNormalChart_inverse_contDiffOn j).contDiffAt
    ((actualSUIdentityNormalChart j).open_target.mem_nhds hX)
  change ContDiffAt ℝ ∞ (fun Y : K => g.val * ((actualSUIdentityNormalChart j).symm Y).val) X
  exact contDiffAt_const.mul hC

theorem actualSUTranslatedNormalManifold (j : n) :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    IsManifold (𝓘(ℝ,K)) ∞ G := by
  letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ Set.range (suTranslatedNormalChart j) at he
  change e' ∈ Set.range (suTranslatedNormalChart j) at he'
  obtain ⟨g,rfl⟩ := he
  obtain ⟨h,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    Set.preimage_id,Set.range_id,Set.inter_univ] using suNormalOverlap_contDiffOn j g h

#print axioms suNormalOverlap_actual
#print axioms suNormalOverlap_contDiffOn
#print axioms suTranslatedNormalChart_inverse_contDiffAt
#print axioms actualSUTranslatedNormalManifold

end
end CannasHarness.Smooth.Ch26SpecialUnitary
