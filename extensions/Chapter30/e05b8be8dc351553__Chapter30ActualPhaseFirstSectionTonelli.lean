import Mathlib.MeasureTheory.Measure.Prod

/-! Phase-first Tonelli on exact Borel sections. Only the jointly
supported actual weight need be measurable; the reduced factor
is finite, so factoring it does not require a supplied joint
fiberwise regularity premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea

variable {Θ C Z : Type*} [MeasurableSpace Θ] [MeasurableSpace C] [MeasurableSpace Z]

def actualCoareaPhaseSection (U : Set (Θ×(C×Z))) (y : C×Z) : Set Θ :=
  (fun θ=>(θ,y)) ⁻¹' U

def actualCoareaPhaseIntegratedWeight (p : Measure Θ) (κ : Θ→ℝ≥0∞)
    (β : C×Z→ℝ≥0∞) (U : Set (Θ×(C×Z))) (y : C×Z) : ℝ≥0∞ :=
  (∫⁻ θ in actualCoareaPhaseSection U y, κ θ ∂p) * β y

def actualCoareaPhaseFirstMomentDensity (p : Measure Θ) (r : Measure Z) (κ : Θ→ℝ≥0∞)
    (β : C×Z→ℝ≥0∞) (U : Set (Θ×(C×Z))) (c : C) : ℝ≥0∞ :=
  ∫⁻ z, actualCoareaPhaseIntegratedWeight p κ β U (c,z) ∂r

theorem actual_coarea_phase_section_borel
    (U : Set (Θ×(C×Z))) (hU : MeasurableSet U) (y : C×Z) :
    MeasurableSet (actualCoareaPhaseSection U y) :=
  (measurable_id.prodMk measurable_const) hU

theorem actual_coarea_phase_section_integral
    (p : Measure Θ) (κ : Θ→ℝ≥0∞) (β : C×Z→ℝ≥0∞)
    (U : Set (Θ×(C×Z))) (hU : MeasurableSet U) (y : C×Z) (hβ : β y≠∞) :
    (∫⁻ θ, U.indicator (fun v=>κ v.1 * β v.2) (θ,y) ∂p) =
      actualCoareaPhaseIntegratedWeight p κ β U y := by
  let S := actualCoareaPhaseSection U y
  have hS := actual_coarea_phase_section_borel U hU y
  have hEq (θ : Θ) :
      U.indicator (fun v=>κ v.1 * β v.2) (θ,y) = S.indicator (fun t=>κ t * β y) θ := by
    by_cases h : θ∈S
    · rw [indicator_of_mem h,indicator_of_mem (show (θ,y)∈U from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show (θ,y)∉U from h)]
  simp_rw [hEq]
  rw [lintegral_indicator hS,lintegral_mul_const' _ _ hβ]
  rfl

variable (p : Measure Θ) [SFinite p] (q : Measure C) [SFinite q] (r : Measure Z) [SFinite r]
  (κ : Θ→ℝ≥0∞) (β : C×Z→ℝ≥0∞) (U : Set (Θ×(C×Z))) (hU : MeasurableSet U)
  (hm : Measurable (U.indicator (fun v=>κ v.1 * β v.2))) (hβ : ∀ y,β y≠∞)

include hU hm hβ in
theorem actual_coarea_phase_integrated_weight_measurable :
    Measurable (actualCoareaPhaseIntegratedWeight p κ β U) := by
  have hMeas : Measurable (fun y : C×Z =>
      ∫⁻ θ, U.indicator (fun v=>κ v.1 * β v.2) (θ,y) ∂p) :=
    hm.lintegral_prod_left'
  exact (funext fun y=>actual_coarea_phase_section_integral p κ β U hU y (hβ y)) ▸ hMeas

include hU hm hβ in
theorem actual_coarea_phase_first_moment_density_measurable :
    Measurable (actualCoareaPhaseFirstMomentDensity p r κ β U) :=
  (actual_coarea_phase_integrated_weight_measurable p κ β U hU hm hβ).lintegral_prod_right'

include hU hm hβ in
/-- Actual phase section for every clock/level coordinate. The outer
clock restriction is exactly the chosen Borel test, including null
or empty phase sections. -/
theorem actual_coarea_phase_first_on_borel_clock_test (V : Set C) (hV : MeasurableSet V) :
    ∫⁻ v in U ∩ (fun z : Θ×(C×Z)=>z.2.1) ⁻¹' V, κ v.1 * β v.2 ∂p.prod (q.prod r)
      = ∫⁻ c in V, actualCoareaPhaseFirstMomentDensity p r κ β U c ∂q := by
  let E := U ∩ (fun z : Θ×(C×Z)=>z.2.1) ⁻¹' V
  let A := (Prod.fst : C×Z→C) ⁻¹' V
  let Γ (v : Θ×(C×Z)) := κ v.1 * β v.2
  let F := actualCoareaPhaseIntegratedWeight p κ β U
  have hA : MeasurableSet A := measurable_fst hV
  have hPre : MeasurableSet (Prod.snd ⁻¹' A : Set (Θ×(C×Z))) := measurable_snd hA
  have hE : MeasurableSet E := hU.inter hPre
  have hΓ : Measurable (E.indicator Γ) := by
    have h := hm.indicator hPre
    rw [indicator_indicator,inter_comm] at h
    exact h
  have hFA : Measurable (A.indicator F) :=
    (actual_coarea_phase_integrated_weight_measurable p κ β U hU hm hβ).indicator hA
  have hPhase (y : C×Z) :
      (∫⁻ θ, E.indicator Γ (θ,y) ∂p) = A.indicator F y := by
    by_cases h : y∈A
    · rw [indicator_of_mem h]
      have hE₁ (θ : Θ) : (θ,y)∈E ↔ (θ,y)∈U := and_iff_left h
      have he : (fun θ=>E.indicator Γ (θ,y))=(fun θ=>U.indicator Γ (θ,y)) := by
        funext θ
        by_cases hUθ : (θ,y)∈U
        · rw [indicator_of_mem ((hE₁ θ).mpr hUθ),indicator_of_mem hUθ]
        · rw [indicator_of_notMem (fun hz=>hUθ ((hE₁ θ).mp hz)),indicator_of_notMem hUθ]
      rw [he]
      exact actual_coarea_phase_section_integral p κ β U hU y (hβ y)
    · rw [indicator_of_notMem h]
      have he : (fun θ=>E.indicator Γ (θ,y))=(0 : Θ→ℝ≥0∞) := by
        funext θ
        exact indicator_of_notMem (show (θ,y)∉E from fun hy=>h hy.2) Γ
      rw [he]
      exact lintegral_zero
  have hClock (c : C) : (∫⁻ z, A.indicator F (c,z) ∂r) =
      V.indicator (actualCoareaPhaseFirstMomentDensity p r κ β U) c := by
    by_cases h : c∈V
    · rw [indicator_of_mem h]
      exact lintegral_congr fun z=>indicator_of_mem (show (c,z)∈A from h) F
    · rw [indicator_of_notMem h]
      have he : (fun z=>A.indicator F (c,z))=(0 : Z→ℝ≥0∞) := by
        funext z
        exact indicator_of_notMem (show (c,z)∉A from h) F
      rw [he]
      exact lintegral_zero
  change (∫⁻ v in E,Γ v ∂p.prod (q.prod r)) = _
  rw [←lintegral_indicator hE,lintegral_prod_symm' _ hΓ]
  simp_rw [hPhase]
  rw [lintegral_prod _ hFA.aemeasurable]
  simp_rw [hClock]
  rw [lintegral_indicator hV]

#print axioms actual_coarea_phase_section_borel
#print axioms actual_coarea_phase_section_integral
#print axioms actual_coarea_phase_first_moment_density_measurable
#print axioms actual_coarea_phase_first_on_borel_clock_test
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
