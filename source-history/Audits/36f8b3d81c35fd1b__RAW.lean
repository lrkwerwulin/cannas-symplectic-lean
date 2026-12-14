import CannasHarness.Chapter26ActualSUTranslatedNormalManifold

/-! Literal inherited topology, genuine left-centered charts, and arbitrary
smooth source/target transition maps on the original complex subgroup. -/

namespace CannasRaw.Ch26ActualSUTranslatedNormal

open Matrix Set
open scoped Matrix.Norms.Operator ContDiff Manifold
open CannasHarness.Smooth.Ch26SpecialUnitary
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "K" => ActualSU n

theorem raw_SU_inherited_topology_smooth_atlas (j : n) :
    letI : ChartedSpace K G := actualSUTranslatedNormalAtlas j
    Topology.IsInducing (fun Q : G => (Q.val : Mat)) ∧
      IsManifold (𝓘(ℝ,K)) ∞ G :=
  ⟨Topology.IsInducing.subtypeVal, actualSUTranslatedNormalManifold j⟩

theorem raw_SU_left_translated_true_chart (j : n) (g Q : G) :
    let e := suTranslatedNormalChart j g
    g ∈ e.source ∧ e g = 0 ∧ e.symm 0 = g ∧
      e Q = actualSUIdentityNormalChart j (g⁻¹*Q) ∧
      (Q ∈ e.source → 0 < (g⁻¹*Q).val.det.re) :=
  ⟨(suTranslatedNormalChart_center j g).1, (suTranslatedNormalChart_center j g).2,
    suTranslatedNormalChart_zero j g, suTranslatedNormalChart_apply j g Q,
    suTranslatedNormalChart_source_positive j g Q⟩

theorem raw_SU_arbitrary_overlap (j : n) (g h : G) :
    let e := (suTranslatedNormalChart j g).symm.trans (suTranslatedNormalChart j h)
    ContDiffOn ℝ ∞ e e.source ∧
      ∀ X ∈ e.source, e X =
        suIdentityChartForwardExtension j ((h⁻¹*g).val * ((actualSUIdentityNormalChart j).symm X).val) :=
  ⟨suNormalOverlap_contDiffOn j g h, fun X hx => suNormalOverlap_actual j g h X hx⟩

theorem raw_SU_translated_inverse_matrix_smooth (j : n) (g : G) :
    ContDiffOn ℝ ∞ (fun X : K => ((suTranslatedNormalChart j g).symm X).val)
      (suTranslatedNormalChart j g).target :=
  fun X hx => (suTranslatedNormalChart_inverse_contDiffAt j g X hx).contDiffWithinAt

#print axioms raw_SU_inherited_topology_smooth_atlas
#print axioms raw_SU_left_translated_true_chart
#print axioms raw_SU_arbitrary_overlap
#print axioms raw_SU_translated_inverse_matrix_smooth

end
end CannasRaw.Ch26ActualSUTranslatedNormal
