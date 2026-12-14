import CannasHarness.Chapter11HoferNativeLocalDefectStrictLeftExhaustion

/-! Every compact strict-left payload of the same Cayley blow-up is
captured by the original source-circle atom at its shrinking physical
center. The real original mass of each image converges by true
Jacobian change of variables; increasing compact exhaustion then
bounds the entire genuine horizontal limit by that one atom. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 31500000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_cayley_exhaustion_limit_area_le_same_source_atom
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hScale : Tendsto ρ atTop (𝓝 0)) (height : ℝ)
    (ν : Measure P) [IsFiniteMeasure ν] (hSupp : ν (nativeRoundBoundary r)ᶜ=0)
    (hWeak : nativeHoferCircleActionWeakLimit
      (fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection n)
        (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)))) ν)
    (p : P) (hp : p∈nativeRoundBoundary r)
    (hCenter : Tendsto (fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) 0)
      atTop (𝓝 p))
    {B : ℝ} (hB : 0≤B)
    (hCap : ∀ n y,y∈nativeHoferRoundDisk r→
      |nativeHoferBishopOriginalHorizontal F n y|≤B/(ρ n)^2)
    (g : P→ℝ) (hPoint : ∀ z∈nativeHoferCROpenLeft,
      Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity F b ρ height n z) atTop (𝓝 (g z))) :
    let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let W := nativeHoferCayleyStrictLeftExhaustion
    let e := fun R=>∫⁻ z in W R,ENNReal.ofReal (g z) ∂volume
    let E₀ := ∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (g z) ∂volume
    (∀ R, e R≤ENNReal.ofReal (ν.real {p}) ∧
      (∀ n,MeasurableSet (T n '' W R) ∧ T n '' W R⊆nativeHoferRoundDisk r) ∧
      Tendsto (fun n=>∫ y in T n '' W R,nativeHoferBishopOriginalHorizontal F n y)
        atTop (𝓝 ((e R).toReal))) ∧
    E₀≤ENNReal.ofReal (ν.real {p}) ∧ Tendsto (fun R=>(e R).toReal) atTop (𝓝 E₀.toReal) := by
  let A := ν.real {p}
  let U := nativeHoferCROpenLeft
  let H := nativeHoferBishopOriginalHorizontal F
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let W := nativeHoferCayleyStrictLeftExhaustion
  let e := fun R=>∫⁻ z in W R,ENNReal.ofReal (g z) ∂volume
  let E₀ := ∫⁻ z in U,ENNReal.ofReal (g z) ∂volume
  let d := nativeHoferBishopSameCayleyUnitDensity F b ρ height
  have hNN : 0≤A := ENNReal.toReal_nonneg
  obtain ⟨hMono,hData,hUnion⟩ := native_hofer_cayley_strict_left_exhaustion_data
  have hAll (R : ℕ) : e R≤ENNReal.ofReal A ∧
      (∀ n,MeasurableSet (T n '' W R) ∧ T n '' W R⊆nativeHoferRoundDisk r) ∧
      Tendsto (fun n=>∫ y in T n '' W R,H n y) atTop (𝓝 ((e R).toReal)) := by
    obtain ⟨hComp,hLeft⟩ := hData R
    have hWM : MeasurableSet (W R) := hComp.isClosed.measurableSet
    have hLim : Tendsto (fun n=>∫⁻ z in W R,ENNReal.ofReal (d n z) ∂volume) atTop (𝓝 (e R)) :=
      actual_native_bishop_Cayley_fixed_left_unit_mass_tends_by_original_density_cap
        F hr hα hX b ρ hρ height hB hCap hComp hLeft g (fun z hz=>hPoint z (hLeft hz))
    have hMaps (n : ℕ) : T n '' W R⊆nativeHoferRoundDisk r := by
      rintro _ ⟨z,hz,rfl⟩
      exact (native_cayley_cartesian_bijective_open hr (hρ n) _
        (native_cayley_radial_dir_unit (b n))).mapsTo (hLeft hz)
    have hExact (n : ℕ) :=
      actual_native_bishop_Cayley_horizontal_area_exact_image F hr hα hX hPos b ρ hρ height n hWM hLeft
    have hi (n : ℕ) : IntegrableOn (H n) (nativeHoferRoundDisk r) :=
      (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hPos n).1
    have hz (n : ℕ) (x : P) (hx : x∈nativeHoferRoundDisk r) : 0≤H n x :=
      (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hPos n).2 x hx
    have hUpp (a : ℝ) (ha : A<a) : e R≤ENNReal.ofReal a := by
      obtain ⟨δ,hδ,hNear⟩ :=
        actual_native_bishop_original_horizontal_small_neighborhood_under_any_upper_atom_threshold
          F hr hα hX hJJ hPos hO hι hK hKO id b ρ hρ ν hSupp hWeak p hp a ha
      have hSmall :=
        native_hofer_cayley_exhaustion_images_shrink_to_same_original_center hr b ρ hρ hScale p hCenter R δ hδ
      refine le_of_tendsto hLim ?_
      filter_upwards [hNear,hSmall] with n hn hsub
      let V := ball p δ∩nativeHoferRoundDisk r
      have hV : MeasurableSet V := measurableSet_ball.inter (native_hofer_round_disk_isOpen r).measurableSet
      have hNH : 0≤ᵐ[(volume : Measure P).restrict V] H n :=
        (ae_restrict_iff' hV).mpr (Eventually.of_forall (fun y hy=>hz n y hy.2))
      have hEv : (∫ y in V,H n y)<a := hn
      have huv : (∫ y in T n '' W R,H n y)≤∫ y in V,H n y :=
        setIntegral_mono_set ((hi n).mono_set inter_subset_right) hNH (Eventually.of_forall hsub)
      exact ((hExact n).2.2).trans_le (ENNReal.ofReal_le_ofReal (huv.trans hEv.le))
    have hFin : e R≠⊤ := ne_of_lt ((hUpp (A+1) (lt_add_one A)).trans_lt ENNReal.ofReal_lt_top)
    have hReal : (e R).toReal≤A := by
      by_contra! hbad
      let a := (A+(e R).toReal)/2
      have ha : A<a := by dsimp [a]; linarith
      have ha' : a<(e R).toReal := by dsimp [a]; linarith
      have hC := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUpp a ha)
      rw [ENNReal.toReal_ofReal (hNN.trans ha.le)] at hC
      exact (not_lt_of_ge hC) ha'
    have hT : Tendsto (fun n=>∫ y in T n '' W R,H n y) atTop (𝓝 ((e R).toReal)) := by
      refine ((ENNReal.tendsto_toReal hFin).comp hLim).congr (fun n=>?_ )
      change (∫⁻ z in W R,ENNReal.ofReal (d n z) ∂volume).toReal=_
      rw [(hExact n).2.2,
        ENNReal.toReal_ofReal (setIntegral_nonneg (hExact n).1 (fun x hx=>hz n x (hMaps n hx)))]
    exact ⟨(ENNReal.ofReal_toReal hFin) ▸ ENNReal.ofReal_le_ofReal hReal,
      fun n=>⟨(hExact n).1,hMaps n⟩,hT⟩
  have hSup : E₀=⨆ R,e R := by
    change (∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (g z) ∂volume)=_
    rw [←hUnion]
    exact setLIntegral_iUnion_of_directed _ hMono.directed_le
  have hE : E₀≤ENNReal.ofReal A := hSup ▸ iSup_le (fun n=>(hAll n).1)
  have hFin : E₀≠⊤ := (hE.trans_lt ENNReal.ofReal_lt_top).ne
  have hSeq : Monotone e := fun _ _ h=>lintegral_mono_set (hMono h)
  have hLim : Tendsto e atTop (𝓝 E₀) := hSup.symm ▸ tendsto_atTop_iSup hSeq
  exact ⟨hAll,hE,(ENNReal.tendsto_toReal hFin).comp hLim⟩

#print axioms actual_native_bishop_original_cayley_exhaustion_limit_area_le_same_source_atom
end CannasHarness.Smooth.Ch11HoferNativeBubble

