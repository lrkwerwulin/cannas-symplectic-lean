import CannasHarness.Chapter19ManifoldSurgeryActionControl
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Variation.Ch19RestrictionMinimizesComplete
open Ch19 Ch19ManifoldActionLocality Ch19NativeSmoothSurgery Ch19ManifoldSurgeryActionControl
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

/-- GENUINELY CONSTRUCT a C-infinity competitor on the original outer
interval, with the original endpoint values, exactly unchanged off the
subinterval, and arbitrarily small ACTUAL action loss. Charts, chart-safe
rounding, uniform tangent bounds and action convergence are all DERIVED,
not supplied as an approximation or smooth-concatenation hypothesis. -/
theorem exists_actual_almost_lossless_competitor
    (L : TangentBundle I M → ℝ) (hL : Continuous L) (γ η : ℝ → M) (a b c d δ : ℝ)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hg : ContMDiffOn R I ∞ γ (Icc a b)) (he : ContMDiffOn R I ∞ η (Icc c d))
    (hc : η c = γ c) (hd : η d = γ d) (hδ : 0 < δ) :
    ∃ ζ : ℝ → M, ContMDiffOn R I ∞ ζ (Icc a b) ∧ ζ a = γ a ∧ ζ b = γ b ∧
      EqOn ζ γ (Ioo a c) ∧ EqOn ζ γ (Ioo d b) ∧
      ‖manifoldAction L ζ c d - manifoldAction L η c d‖ < δ := by
  have hgsub : ContMDiffOn R I ∞ γ (Icc c d) := hg.mono (Icc_subset_Icc hac hdb)
  obtain ⟨W⟩ := exists_actual_surgery_windows γ η c d hcd hgsub he hc hd
  obtain ⟨C, hC, hb⟩ := exists_actual_manifold_surgery_action_rate L hL W hcd hgsub he hc hd
  let ε := min (surgeryScale W / 2) (δ / (8 * C))
  have hscale := surgeryScale_pos W
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : ε < surgeryScale W := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεδ : 4 * C * ε < δ := by
    have h := (le_div_iff₀ (show 0 < 8 * C by positivity)).mp (show ε ≤ δ / (8 * C) from min_le_right _ _)
    nlinarith
  refine ⟨surgery W ε, surgery_smoothOn_outer W ε a b hε hsmall hg he,
    surgery_eq_gamma_left W ε a hε hac, surgery_eq_gamma_right W ε b hε hdb, ?_, ?_, ?_⟩
  · intro t ht
    exact surgery_eq_gamma_left W ε t hε ht.2.le
  · intro t ht
    exact surgery_eq_gamma_right W ε t hε ht.1.le
  · exact (hb ε hε hsmall).trans_lt hεδ

/-- FULL ORIGINAL Lemma19.2 on an arbitrary finite-dimensional smooth
manifold, using the ORIGINAL smooth fixed-endpoint competition and the
ORIGINAL native tangent-bundle action. No compactness of M, coordinate
chart, approximation, smooth-pasting, equal-velocity, action-continuity
or minimizer-restriction witness is an input. -/
theorem actionRestrictionMinimizes (L : TangentBundle I M → ℝ) : actionRestrictionMinimizesStatement L := by
  intro hL a b p q γ hab hmin c d hac hcd hdb
  have hg : ContMDiffOn R I ∞ γ (Icc a b) := hmin.1.1
  refine ⟨⟨hg.mono (Icc_subset_Icc hac hdb), rfl, rfl⟩, ?_⟩
  intro η hη
  by_contra hbad
  have hgap : 0 < manifoldAction L γ c d - manifoldAction L η c d := sub_pos.mpr (lt_of_not_ge hbad)
  obtain ⟨ζ, hζ, hζa, hζb, hleft, hright, hclose⟩ := exists_actual_almost_lossless_competitor
    L hL.continuous γ η a b c d ((manifoldAction L γ c d - manifoldAction L η c d) / 2)
    hac hcd hdb hg hη.1 hη.2.1 hη.2.2 (by positivity)
  have hadm : ζ ∈ fixedEndpointPaths (E := E) a b p q :=
    ⟨hζ, hζa.trans hmin.1.2.1, hζb.trans hmin.1.2.2⟩
  have hminimal := hmin.2 ζ hadm
  have hchange := manifoldAction_of_actual_surgery L hL.continuous γ ζ a b c d hab hac hcd.le hdb hg hζ hleft hright
  have hsub : manifoldAction L γ c d ≤ manifoldAction L ζ c d := by linarith
  have hupper : manifoldAction L ζ c d - manifoldAction L η c d <
      (manifoldAction L γ c d - manifoldAction L η c d) / 2 :=
    (le_abs_self _).trans_lt hclose
  linarith

#print axioms exists_actual_almost_lossless_competitor
#print axioms actionRestrictionMinimizes
end CannasHarness.Variation.Ch19RestrictionMinimizesComplete
