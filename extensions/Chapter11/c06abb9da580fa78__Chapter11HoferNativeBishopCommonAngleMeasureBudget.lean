import CannasHarness.Chapter11HoferNativeBishopCommonAngleDensity

/-! Equality as Borel measures, not just equality of full masses:
the same genuine positive original circle action is the pushforward
of the original oriented contact density on the common interval (0,1].
Then the fixed characteristic disk gives a real uniform finite budget. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

private theorem native_hofer_periodic_lintegral_translate_Ioc
    (g : ℝ→ℝ≥0∞) (hg : Measurable g) (hP : Periodic g 1) (a b : ℝ) :
    (∫⁻ t in Ioc (a+1) (b+1),g t) =∫⁻ t in Ioc a b,g t := by
  let f := fun t : ℝ=>t+1
  have h : MeasurePreserving f (volume : Measure ℝ) volume :=
    measurePreserving_add_right _ (1:ℝ)
  have hp : f ⁻¹' Ioc (a+1) (b+1)=Ioc a b := by
    ext t
    change (a+1<t+1 ∧ t+1≤b+1) ↔ (a<t ∧ t≤b)
    exact and_congr (by constructor <;> intro h' <;> linarith)
      (by constructor <;> intro h' <;> linarith)
  have he := h.setLIntegral_comp_preimage (s:= Ioc (a+1) (b+1)) measurableSet_Ioc hg
  rw [hp] at he
  exact he.symm.trans (lintegral_congr (fun t=>hP t))

private theorem native_hofer_periodic_full_lintegral_one_turn
    (g : ℝ→ℝ≥0∞) (hg : Measurable g) (hP : Periodic g 1)
    (a : ℝ) (hL : -1≤a) (hR : a≤1) :
    (∫⁻ t in Ioc a (a+1),g t) =∫⁻ t in Ioc (0:ℝ) 1,g t := by
  have hA (p q r : ℝ) (h : p≤q) (hh : q≤r) :
      (∫⁻ t in Ioc p r,g t)=(∫⁻ t in Ioc p q,g t)+(∫⁻ t in Ioc q r,g t) := by
    rw [←Ioc_union_Ioc_eq_Ioc h hh,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  by_cases h : 0≤a
  · have ht := native_hofer_periodic_lintegral_translate_Ioc g hg hP 0 a
    rw [zero_add] at ht
    calc
      _=(∫⁻ t in Ioc a 1,g t)+(∫⁻ t in Ioc 1 (a+1),g t) :=
        hA a 1 (a+1) hR (by linarith)
      _=_ := by rw [ht,add_comm,←hA 0 a 1 h hR]
  · have h₀ : a≤0 := le_of_not_ge h
    have h₁ : (0:ℝ)≤a+1 := by linarith
    have h₂ : a+1≤1 := by linarith
    have ht := native_hofer_periodic_lintegral_translate_Ioc g hg hP a 0
    rw [zero_add] at ht
    calc
      _=(∫⁻ t in Ioc a 0,g t)+(∫⁻ t in Ioc 0 (a+1),g t) := hA a 0 (a+1) h₀ h₁
      _=_ := by rw [←ht,add_comm,←hA 0 (a+1) 1 h₁ h₂]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_original_Cayley_contact_measure_eq_fixed_angle_measure
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) {U : Set P} (hU : IsOpen U)
    (hu : ContMDiffOn IP IE ∞ u U) {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (hD : nativeHoferRoundClosedDisk r⊆U) (q : ℂ) (hq : ‖q‖=1) :
    nativeHoferOriginalCircleContactMeasure α u (nativeHoferOriginalCayleySeamArc r ρ q)=
      nativeHoferOriginalFixedAngleCircleMeasure α u r := by
  let φ := nativeHoferCayleyAngle r ρ q
  let a := nativeHoferCayleyAngleOffset q
  let γ := nativeHoferCircle r
  let e := nativeHoferOriginalCayleySeamArc r ρ q
  let A := nativeHoferOriginalArcContactDensity α u e
  let d := nativeHoferOriginalAngleContactDensity α u r
  let v := nativeHoferCayleyAngleVelocity r ρ
  have he : e=γ∘φ := native_hofer_Cayley_seam_is_actual_common_angle r ρ q hq
  obtain ⟨ha,hMono,hDφ,hRange⟩ := native_hofer_Cayley_angle_velocity_range hr hρ q
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun t=>(hDφ t).2.continuousAt
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun s=>
    (native_hofer_circle_velocity_hasDerivAt r s).continuousAt
  have hE : Continuous e := he.symm ▸ hγ.comp hφ
  have hF (t : ℝ) : A t=v t*d (φ t) :=
    actual_native_Cayley_seam_contact_density_changes_by_positive_angle_velocity α u hU hu hr hρ hD q hq t
  obtain ⟨hC,hPer⟩ := actual_native_fixed_angle_contact_density_continuous_periodic α hα u hU hu r hD
  have hγPer : Periodic γ 1 := (native_hofer_fixed_circle_one_period r).1
  refine Measure.ext fun V hV=>?_ 
  let W := γ ⁻¹' V
  let g := W.indicator (fun s=>ENNReal.ofReal (d s))
  have hW : MeasurableSet W := hγ.measurable hV
  have hg : Measurable g := (hC.measurable.ennreal_ofReal).indicator hW
  have hPerG : Periodic g 1 := by
    intro s
    have heq : (s+1∈W) ↔ s∈W := by
      change γ (s+1)∈V ↔ γ s∈V
      rw [hγPer s]
    change W.indicator (fun t=>ENNReal.ofReal (d t)) (s+1) =
      W.indicator (fun t=>ENNReal.ofReal (d t)) s
    by_cases hs : s∈W
    · rw [indicator_of_mem (heq.mpr hs),indicator_of_mem hs]
      exact congrArg ENNReal.ofReal (hPer s)
    · rw [indicator_of_notMem (fun h=>hs (heq.mp h)),indicator_of_notMem hs]
  have heV : MeasurableSet (e ⁻¹' V) := hE.measurable hV
  change Measure.map e ((volume : Measure ℝ).withDensity (fun t=>ENNReal.ofReal (A t))) V=
    Measure.map γ (((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
      (fun t=>ENNReal.ofReal (d t))) V
  rw [Measure.map_apply hE.measurable hV,Measure.map_apply hγ.measurable hV,
    withDensity_apply _ heV,withDensity_apply _ hW,Measure.restrict_restrict hW]
  calc
    (∫⁻ t in e ⁻¹' V,ENNReal.ofReal (A t))=
      ∫⁻ t,(e ⁻¹' V).indicator (fun s=>ENNReal.ofReal (A s)) t :=
        (lintegral_indicator heV _).symm
    _=∫⁻ t in (univ : Set ℝ),ENNReal.ofReal (|v t|) * g (φ t) := by
      rw [Measure.restrict_univ]
      apply lintegral_congr
      intro t
      have hm : t∈e ⁻¹' V ↔ φ t∈W := by
        change e t∈V ↔ γ (φ t)∈V
        rw [he,Function.comp_apply]
      by_cases ht : t∈e ⁻¹' V
      · rw [indicator_of_mem ht]
        change ENNReal.ofReal (A t)=ENNReal.ofReal (|v t|) * 
          W.indicator (fun s=>ENNReal.ofReal (d s)) (φ t)
        rw [indicator_of_mem (hm.mp ht),hF,abs_of_pos ((hDφ t).1)]
        exact ENNReal.ofReal_mul ((hDφ t).1.le)
      · rw [indicator_of_notMem ht]
        change 0=ENNReal.ofReal (|v t|) * W.indicator (fun s=>ENNReal.ofReal (d s)) (φ t)
        rw [indicator_of_notMem (fun h=>ht (hm.mpr h)),mul_zero]
    _=∫⁻ s in φ '' (univ : Set ℝ),g s :=
      (lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
        (fun t _=>(hDφ t).2.hasDerivWithinAt) hMono.injective.injOn g).symm
    _=∫⁻ s in Ioc a (a+1),g s := by
      rw [show φ '' (univ : Set ℝ)=Ioo a (a+1) from hRange,restrict_Ioo_eq_restrict_Ioc]
    _=∫⁻ s in Ioc (0:ℝ) 1,g s := native_hofer_periodic_full_lintegral_one_turn g hg hPerG a ha.1 ha.2
    _=∫⁻ s in W∩Ioc (0:ℝ) 1,ENNReal.ofReal (d s) := setLIntegral_indicator hW _

variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_fixed_angle_interval_mass
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (n : ℕ) (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    let u := F.projection n
    nativeHoferFixedAngleActionMeasure α u r (Ioc a b)=
      ENNReal.ofReal (∫ t in a..b,nativeHoferOriginalAngleContactDensity α u r t) := by
  let u := F.projection n
  let d := nativeHoferOriginalAngleContactDensity α u r
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hC := (actual_native_fixed_angle_contact_density_continuous_periodic α hα u
    (F.isOpen_neighborhood n) (F.projection_smooth n) r (F.roundClosed_subset n)).1
  have hI : Integrable d μ := (hC.intervalIntegrable a b).1
  have hS : Ioc a b⊆Ioc (0:ℝ) 1 := fun _ ht=>⟨ha.trans_lt ht.1,ht.2.trans hb⟩
  have hN : 0≤ᵐ[μ] d := (ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall
    fun t ht=>actual_native_bishop_fixed_angle_contact_density_nonnegative F hr hα hX hJJ hPos n t
      ⟨ha.trans ht.1.le,ht.2.trans hb⟩
  change ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity (fun t=>ENNReal.ofReal (d t))
      (Ioc a b)=ENNReal.ofReal (∫ t in a..b,d t)
  rw [withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict_of_subset hS,
    ←ofReal_integral_eq_lintegral_ofReal hI hN,intervalIntegral.integral_of_le hab]

theorem actual_native_bishop_fixed_angle_and_circle_total_common_finite_budget
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hK : IsCompact K) (hKU : K⊆U) :
    let C := nativeFixedCharacteristicContactArea α ι K
    0≤C ∧ ENNReal.ofReal C<(∞:ℝ≥0∞) ∧
    ∀ (n : ℕ) (b : P) (ρ : ℝ),0<ρ→
      let u := F.projection n
      let e := nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b)
      let ν := nativeHoferFixedAngleActionMeasure α u r
      let μ := nativeHoferOriginalCircleContactMeasure α u e
      let A := nativeDiskSignedBoundaryAction α u r
      μ=Measure.map (nativeHoferCircle r) ν ∧
      ν (Icc (0:ℝ) 1)ᶜ=0 ∧
      ν univ=ENNReal.ofReal A ∧ μ univ=ENNReal.ofReal A ∧
      μ univ≤ENNReal.ofReal C ∧ ν univ≤ENNReal.ofReal C := by
  let C := nativeFixedCharacteristicContactArea α ι K
  have hBudget := actual_native_characteristic_bishop_original_budget F hr hα hX hPos hU hι hK hKU
  refine ⟨hBudget.1,hBudget.2.1,fun n b ρ hρ=>?_⟩
  let u := F.projection n
  let ν := nativeHoferFixedAngleActionMeasure α u r
  let e := nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b)
  let μ := nativeHoferOriginalCircleContactMeasure α u e
  let A := nativeDiskSignedBoundaryAction α u r
  let d := nativeHoferOriginalAngleContactDensity α u r
  have he : μ=Measure.map (nativeHoferCircle r) ν :=
    actual_native_original_Cayley_contact_measure_eq_fixed_angle_measure α hα u
      (F.isOpen_neighborhood n) (F.projection_smooth n) hr hρ (F.roundClosed_subset n)
      (nativeCayleyRadialDir b) (native_cayley_radial_dir_unit b)
  have hSupport : ν (Icc (0:ℝ) 1)ᶜ=0 := by
    have hMeas : MeasurableSet (Icc (0:ℝ) 1)ᶜ := measurableSet_Icc.compl
    have hEmpty : (Icc (0:ℝ) 1)ᶜ∩Ioc 0 1=∅ := by
      ext t
      exact ⟨fun ht=>(ht.1 (Ioc_subset_Icc_self ht.2)).elim,False.elim⟩
    change (((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity (fun t=>ENNReal.ofReal (d t)))
      (Icc (0:ℝ) 1)ᶜ=0
    rw [withDensity_apply _ hMeas,Measure.restrict_restrict hMeas,hEmpty]
    simp
  have hf : ν univ=ν (Ioc (0:ℝ) 1) := by
    change ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity (fun t=>ENNReal.ofReal (d t)) univ =
      ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity (fun t=>ENNReal.ofReal (d t)) (Ioc 0 1)
    rw [withDensity_apply _ MeasurableSet.univ,withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_univ,Measure.restrict_restrict_of_subset Subset.rfl]
  have hv : ν univ=ENNReal.ofReal A :=
    hf.trans (actual_native_bishop_fixed_angle_interval_mass F hr hα hX hJJ hPos n 0 1 le_rfl zero_le_one le_rfl)
  have hm : μ univ=ENNReal.ofReal A := by
    have hG : Continuous (nativeHoferCircle r) := continuous_iff_continuousAt.mpr fun t=>
      (native_hofer_circle_velocity_hasDerivAt r t).continuousAt
    rw [he,Measure.map_apply hG.measurable MeasurableSet.univ,preimage_univ,hv]
  have hCap : ENNReal.ofReal A≤ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal ((le_abs_self A).trans (hBudget.2.2 n).2.1)
  exact ⟨he,hSupport,hv,hm,hm.le.trans hCap,hv.le.trans hCap⟩

#print axioms actual_native_original_Cayley_contact_measure_eq_fixed_angle_measure
#print axioms actual_native_bishop_fixed_angle_interval_mass
#print axioms actual_native_bishop_fixed_angle_and_circle_total_common_finite_budget
end CannasHarness.Smooth.Ch11HoferNativeBubble

