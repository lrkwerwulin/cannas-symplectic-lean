import CannasHarness.Chapter05ActualBilliardRecurrence
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal ContDiff RealInnerProductSpace
open CannasHarness.Smooth
open Ch05QuotientChartMeasure Ch05ChartPatchBilliardMeasure Ch05GlobalBilliardMeasure
open Ch05ActualBilliardRecurrence Ch05CanonicalAnnulusArea Ch05NativeArclengthCharts
open Ch05PhaseProductHomeomorph Ch05NativeQuotientAnnulus Ch05OriginalChiCircle Ch05OriginalChiAnnulus
open Ch05InwardChordHomeomorph Ch05ContinuousSpecularReturn
namespace IndependentGate

theorem raw_fundamental_map (c : ℝ) :
    Measure.map (fundamentalRepresentative c) annulusArea =
      ((volume : Measure (ℝ × ℝ)).restrict (Ioc c (c + 1) ×ˢ Ioo (-1 : ℝ) 1)) :=
  (fundamentalRepresentative_measurePreserving c).map_eq

theorem raw_chart_measure (c : ℝ) (s : Set (ℝ × ℝ)) (hsm : MeasurableSet s)
    (hsrc : s ⊆ (arclengthChart c).source) :
    annulusArea (arclengthChart c '' s) = volume s :=
  arclengthChart_measure_image c s hsm hsrc

theorem raw_half_rectangle_mass :
    annulusArea (arclengthChart 0 '' (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))) = 1 / 2 := by
  rw [arclengthChart_measure_image 0 _ (measurableSet_Ioo.prod measurableSet_Ioo)]
  · change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = _
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    norm_num
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · intro x hx
    rw [arclengthChart_source]
    exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

theorem raw_two_actual_cuts (z : QuotientAnnulus) :
    z ∈ (arclengthChart 0).target ∨ z ∈ (arclengthChart (1 / 2)).target :=
  two_arclength_targets_cover z

theorem raw_inverse_chart (c : ℝ) (B : Set QuotientAnnulus) (hB : MeasurableSet B)
    (hsub : B ⊆ (arclengthChart c).target) :
    volume ((arclengthChart c).symm '' B) = annulusArea B :=
  arclengthChart_inverse_measure c B hB hsub

section Actual
variable (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
variable (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
variable (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
variable (hId : BookOneTurnIdentification χ)
local notation "A" => chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId
local notation "R" => billiardReturnHomeomorph K hK hs χ hχ hb hu hp
local notation "H" => chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId

theorem raw_actual_patch (ci co : ℝ) (B : Set QuotientAnnulus) (hB : MeasurableSet B)
    (hin : B ⊆ (arclengthChart ci).target) (hout : B ⊆ A ⁻¹' (arclengthChart co).target) :
    annulusArea (A '' B) = annulusArea B :=
  actual_billiard_patch_measure K hK hs χ hχ hb hu hp hId ci co B hB hin hout

theorem raw_actual_global_image (B : Set QuotientAnnulus) (hB : MeasurableSet B) :
    annulusArea (A '' B) = annulusArea B :=
  actual_billiard_area_image K hK hs χ hχ hb hu hp hId B hB

theorem raw_actual_native_map : Measure.map A annulusArea = annulusArea :=
  (actual_billiard_measurePreserving K hK hs χ hχ hb hu hp hId).map_eq

theorem raw_actual_preimage (B : Set QuotientAnnulus) (hB : MeasurableSet B) :
    annulusArea (A ⁻¹' B) = annulusArea B :=
  (actual_billiard_measurePreserving K hK hs χ hχ hb hu hp hId).measure_preimage hB.nullMeasurableSet

theorem raw_original_neighborhood_return (p : QuotientAnnulus) (V : Set QuotientAnnulus) (hV : V ∈ 𝓝 p) :
    ∃ q ∈ V, ∃ N : ℕ, 0 < N ∧ A^[N] q ∈ V :=
  actual_billiard_eternal_return K hK hs χ hχ hb hu hp hId p V hV

theorem raw_arbitrarily_late (p : QuotientAnnulus) (V : Set QuotientAnnulus) (hV : V ∈ 𝓝 p) (L : ℕ) :
    ∃ q ∈ V, ∃ N : ℕ, L < N ∧ A^[N] q ∈ V :=
  actual_billiard_arbitrarily_late_return K hK hs χ hχ hb hu hp hId p V hV L

include hId in
theorem raw_physical_neighborhood_return (p : InwardPhase K) (V : Set (InwardPhase K)) (hV : V ∈ 𝓝 p) :
    ∃ q ∈ V, ∃ N : ℕ, 0 < N ∧ R^[N] q ∈ V :=
  actual_physical_billiard_eternal_return K hK hs χ hχ hb hu hp hId p V hV

theorem raw_physical_all_iterates (N : ℕ) (s : InwardPhase K) : H (R^[N] s) = A^[N] (H s) :=
  actual_physical_iteration_conjugacy K hK hs χ hχ hb hu hp hId N s

theorem raw_positive_set (B : Set QuotientAnnulus) (hB : NullMeasurableSet B annulusArea)
    (hpos : annulusArea B ≠ 0) : ∃ q ∈ B, ∃ N : ℕ, 0 < N ∧ A^[N] q ∈ B :=
  actual_billiard_positive_set_return K hK hs χ hχ hb hu hp hId B hB hpos
end Actual

#print axioms raw_fundamental_map
#print axioms raw_chart_measure
#print axioms raw_half_rectangle_mass
#print axioms raw_two_actual_cuts
#print axioms raw_inverse_chart
#print axioms raw_actual_patch
#print axioms raw_actual_global_image
#print axioms raw_actual_native_map
#print axioms raw_actual_preimage
#print axioms raw_original_neighborhood_return
#print axioms raw_arbitrarily_late
#print axioms raw_physical_neighborhood_return
#print axioms raw_physical_all_iterates
#print axioms raw_positive_set
end IndependentGate
