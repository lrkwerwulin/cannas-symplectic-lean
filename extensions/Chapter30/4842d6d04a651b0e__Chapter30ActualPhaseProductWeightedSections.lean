import CannasHarness.Chapter30ActualPhaseFirstSectionTonelli

/-! Exact Borel weighted mass when only the phase coordinate
changes. A single true chart only transports the mass of its
actual sections. For a complete product with a probability Haar
phase, its whole phase integrates to exactly one. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea

variable {D G C Z : Type*} [MeasurableSpace D] [MeasurableSpace G]
  [MeasurableSpace C] [MeasurableSpace Z]

def actualCoareaFixedClockSection (U : Set (C×Z)) (c : C) : Set Z :=
  (fun z=>(c,z)) ⁻¹' U

theorem actual_coarea_fixed_clock_section_borel (U : Set (C×Z)) (hU : MeasurableSet U) (c : C) :
    MeasurableSet (actualCoareaFixedClockSection U c) :=
  (measurable_const.prodMk measurable_id) hU

theorem actual_phase_product_weighted_sections
    (p : Measure D) [SFinite p] (q : Measure (C×Z)) [SFinite q]
    (ρ : C×Z→ℝ≥0∞) (hρ : Measurable ρ) (hFin : ∀ y,ρ y≠∞)
    (A : Set (D×(C×Z))) (hA : MeasurableSet A) :
    (∫⁻ v in A,ρ v.2 ∂p.prod q) =
      ∫⁻ z,p (actualCoareaPhaseSection A z)*ρ z ∂q := by
  classical
  have hm : Measurable (A.indicator (fun v : D×(C×Z)=>ρ v.2)) :=
    (hρ.comp measurable_snd).indicator hA
  rw [←lintegral_indicator hA,lintegral_prod_symm' _ hm]
  apply lintegral_congr
  intro z
  have h := actual_coarea_phase_section_integral p (fun _=>1) ρ A hA z (hFin z)
  simp only [one_mul] at h
  rw [h]
  unfold actualCoareaPhaseIntegratedWeight
  rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]

/-- The change is genuinely on the phase coordinate alone. The
matched Borel test can be nonrectangular, so its individual
phase sections are compared before integrating the slice. -/
theorem actual_phase_product_weighted_phase_image
    (p : Measure D) [SFinite p] (H : Measure G) [SFinite H]
    (q : Measure (C×Z)) [SFinite q] (f : D→G) (S : Set D)
    (hPhase : ∀ T : Set D,MeasurableSet T → T⊆S → H (f '' T)=p T)
    (ρ : C×Z→ℝ≥0∞) (hρ : Measurable ρ) (hFin : ∀ z,ρ z≠∞)
    (A : Set (D×(C×Z))) (hA : MeasurableSet A) (hSub : A⊆S×ˢ (univ:Set (C×Z)))
    (hIm : MeasurableSet ((fun z : D×(C×Z)=>(f z.1,z.2)) '' A)) :
    ∫⁻ v in ((fun z : D×(C×Z)=>(f z.1,z.2)) '' A),ρ v.2 ∂H.prod q =
      ∫⁻ v in A,ρ v.2 ∂p.prod q := by
  let L (v : D×(C×Z)) : G×(C×Z) := (f v.1,v.2)
  rw [actual_phase_product_weighted_sections H q ρ hρ hFin _ hIm,
    actual_phase_product_weighted_sections p q ρ hρ hFin A hA]
  apply lintegral_congr
  intro y
  have hEq : actualCoareaPhaseSection (L '' A) y=f '' actualCoareaPhaseSection A y := by
    ext g
    constructor
    · rintro ⟨⟨t,z⟩,h,he⟩
      change (f t,z)=(g,y) at he
      have hz : z=y := congrArg Prod.snd he
      exact ⟨t,hz ▸ h,congrArg Prod.fst he⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(t,y),ht,rfl⟩
  change H (actualCoareaPhaseSection (L '' A) y)*ρ y=p (actualCoareaPhaseSection A y)*ρ y
  rw [hEq,hPhase _ (actual_coarea_phase_section_borel A hA y) (fun _ ht=>(hSub ht).1)]

/-- Only the complete product has the exact full-phase factor 1. -/
theorem actual_probability_phase_full_product_clock_mass
    (p : Measure D) [IsProbabilityMeasure p] (q : Measure C) [SFinite q]
    (r : Measure Z) [SFinite r] (ρ : C×Z→ℝ≥0∞) (hρ : Measurable ρ) (hFin : ∀ y,ρ y≠∞)
    (B : Set (C×Z)) (hB : MeasurableSet B) (V : Set C) (hV : MeasurableSet V) :
    ∫⁻ v in ((univ : Set D) ×ˢ (B∩(Prod.fst : C×Z→C) ⁻¹' V)),ρ v.2 ∂p.prod (q.prod r) =
      ∫⁻ c in V, (∫⁻ z in actualCoareaFixedClockSection B c,ρ (c,z) ∂r) ∂q := by
  classical
  let T := B∩(Prod.fst : C×Z→C) ⁻¹' V
  have hT : MeasurableSet T := hB.inter (measurable_fst hV)
  rw [actual_phase_product_weighted_sections p (q.prod r) ρ hρ hFin _ (MeasurableSet.univ.prod hT)]
  have hPhase (y : C×Z) :
      p (actualCoareaPhaseSection (univ ×ˢ T) y)*ρ y = T.indicator ρ y := by
    by_cases h : y∈T
    · have he : actualCoareaPhaseSection (univ ×ˢ T) y = (univ : Set D) := by
        ext t
        simp [actualCoareaPhaseSection,h]
      rw [he,measure_univ,one_mul,indicator_of_mem h]
    · have he : actualCoareaPhaseSection (univ ×ˢ T) y = (∅ : Set D) := by
        ext t
        simp [actualCoareaPhaseSection,h]
      rw [he,measure_empty,zero_mul,indicator_of_notMem h]
  simp_rw [hPhase]
  rw [lintegral_prod _ (hρ.indicator hT).aemeasurable,←lintegral_indicator hV]
  apply lintegral_congr
  intro c
  by_cases h : c∈V
  · rw [indicator_of_mem h]
    rw [←lintegral_indicator (actual_coarea_fixed_clock_section_borel B hB c)]
    apply lintegral_congr
    intro z
    by_cases hZ : z∈actualCoareaFixedClockSection B c
    · exact (indicator_of_mem (show (c,z)∈T from ⟨hZ,h⟩) _).trans (indicator_of_mem hZ (fun z : Z=>ρ (c,z))).symm
    · exact (indicator_of_notMem (show (c,z)∉T from fun hT=>hZ hT.1) _).trans
        (indicator_of_notMem hZ (fun z : Z=>ρ (c,z))).symm
  · rw [indicator_of_notMem h]
    have hz : (fun z=>T.indicator ρ (c,z))=(0 : Z→ℝ≥0∞) := by
      funext z
      exact indicator_of_notMem (show (c,z)∉T from fun hT=>h hT.2) _
    rw [hz]
    exact lintegral_zero

theorem actual_fixed_clock_section_weight_measurable
    (r : Measure Z) [SFinite r] (ρ : C×Z→ℝ≥0∞) (hρ : Measurable ρ)
    (B : Set (C×Z)) (hB : MeasurableSet B) :
    Measurable (fun c=>∫⁻ z in actualCoareaFixedClockSection B c,ρ (c,z) ∂r) := by
  classical
  have hm : Measurable (fun c : C=>∫⁻ z : Z,B.indicator ρ (c,z) ∂r) :=
    (hρ.indicator hB).lintegral_prod_right'
  have he : (fun c : C=>∫⁻ z : Z,B.indicator ρ (c,z) ∂r) =
      (fun c=>∫⁻ z in actualCoareaFixedClockSection B c,ρ (c,z) ∂r) := by
    funext c
    rw [←lintegral_indicator (actual_coarea_fixed_clock_section_borel B hB c)]
    apply lintegral_congr
    intro z
    by_cases hz : z∈actualCoareaFixedClockSection B c
    · rw [indicator_of_mem hz,indicator_of_mem (show (c,z)∈B from hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (show (c,z)∉B from hz)]
  exact he ▸ hm

#print axioms actual_coarea_fixed_clock_section_borel
#print axioms actual_phase_product_weighted_sections
#print axioms actual_phase_product_weighted_phase_image
#print axioms actual_probability_phase_full_product_clock_mass
#print axioms actual_fixed_clock_section_weight_measurable
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
