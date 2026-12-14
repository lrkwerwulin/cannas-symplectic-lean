import CannasHarness.Chapter11HoferNativeLocalDefectWeightedExtrema

/-! Exact original physical residual after removing the true Cayley
image of a fixed strict-left window. The local measure is the actual
original dα horizontal area, with its original characteristic cap.
The quantified, weighted iterated defect uses ordinary convergence
only for exhaustion-image masses, never fixed physical ball masses. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 33000000
set_option synthInstance.maxHeartbeats 1570000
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

private theorem native_hofer_original_disk_area_measure_real_on_subdomain
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ) (V : Set P) (hV : MeasurableSet V) (hIn : V⊆nativeHoferRoundDisk r) :
    let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
    Λ.real V=∫ y in V,nativeHoferBishopOriginalHorizontal F n y := by
  obtain ⟨hNN,hM⟩ := actual_native_bishop_original_disk_horizontal_area_measure_subdomain
    F hr hα hX hPos n V hV
  rw [inter_eq_left.mpr hIn] at hNN hM
  change ENNReal.toReal (nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r V)=_
  rw [hM,ENNReal.toReal_ofReal hNN]
  rfl

theorem actual_native_bishop_original_horizontal_weighted_subdomain_is_literal
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ) (V : Set P) (hV : MeasurableSet V) (hIn : V⊆nativeHoferRoundDisk r)
    (f : P→ℝ) :
    let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
    (∫ x in V,f x ∂Λ)=∫ x in V,f x*nativeHoferBishopOriginalHorizontal F n x := by
  let D := nativeHoferRoundDisk r
  let H := nativeHoferBishopOriginalHorizontal F n
  change (∫ x,f x ∂((((volume : Measure P).restrict D).withDensity
    (fun y=>ENNReal.ofReal (H y))).restrict V))=_
  rw [restrict_withDensity hV,Measure.restrict_restrict hV,inter_eq_left.mpr hIn]
  obtain ⟨hI,hNN⟩ := actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hPos n
  have hI' : Integrable H ((volume : Measure P).restrict V) := hI.mono_set hIn
  rw [integral_withDensity_eq_integral_toReal_smul₀ hI'.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure P)) hV] with x hx
  change (ENNReal.ofReal (H x)).toReal • f x=f x*H x
  have h0 : 0≤H x := hNN x (hIn hx)
  rw [ENNReal.toReal_ofReal h0,smul_eq_mul,mul_comm]

theorem actual_native_bishop_same_circle_atom_local_horizontal_defect_iterated_weighted_limits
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
    let A := ν.real {p}
    E₀≤ENNReal.ofReal A ∧ 0≤A-E₀.toReal ∧
      ∀ (f : P→ℝ),Continuous f→
        let Q := fun R δ n=>∫ y in (ball p δ∩nativeHoferRoundDisk r) \ (T n '' W R),
          f y*nativeHoferBishopOriginalHorizontal F n y
        (∀ R,
          Tendsto (fun δ=>liminf (Q R δ) atTop) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f p*(A-(e R).toReal))) ∧
          Tendsto (fun δ=>limsup (Q R δ) atTop) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f p*(A-(e R).toReal)))) ∧
        Tendsto (fun R=>f p*(A-(e R).toReal)) atTop (𝓝 (f p*(A-E₀.toReal))) := by
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let W := nativeHoferCayleyStrictLeftExhaustion
  let H := nativeHoferBishopOriginalHorizontal F
  let e := fun R=>∫⁻ z in W R,ENNReal.ofReal (g z) ∂volume
  let E₀ := ∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (g z) ∂volume
  let A := ν.real {p}
  let D := nativeHoferRoundDisk r
  let C := nativeFixedCharacteristicContactArea α ι K
  let Λ := fun n=>nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
  obtain ⟨hNative,hE,hEa⟩ := actual_native_bishop_original_cayley_exhaustion_limit_area_le_same_source_atom
    F hr hα hX hJJ hPos hO hι hK hKO b ρ hρ hScale height ν hSupp hWeak p hp hCenter hB hCap g hPoint
  have hNon : 0≤A-E₀.toReal := by
    have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rw [ENNReal.toReal_ofReal (show 0≤A from ENNReal.toReal_nonneg)] at hU
    exact sub_nonneg.mpr hU
  have hData (n : ℕ) := actual_native_bishop_original_disk_horizontal_area_measure_whole_cap
    F hr hα hX hPos hO hι hK hKO n
  have hC : 0≤C := (hData 0).1
  have hFin (n : ℕ) : IsFiniteMeasure (Λ n) := (hData n).2.1
  have hCapN (n : ℕ) : (Λ n).real univ≤C := by
    have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hData n).2.2.2
    rw [ENNReal.toReal_ofReal hC] at hU
    exact hU
  have hD : MeasurableSet D := (native_hofer_round_disk_isOpen r).measurableSet
  have hCo (n : ℕ) (V : Set P) (hV : MeasurableSet V) (hS : V⊆D) :
      (Λ n).real V=∫ x in V,H n x :=
    native_hofer_original_disk_area_measure_real_on_subdomain F hr hα hX hPos n V hV hS
  have hCoBall (n : ℕ) (δ : ℝ) : (Λ n).real (ball p δ∩D)=∫ x in ball p δ∩D,H n x :=
    hCo n _ (measurableSet_ball.inter hD) inter_subset_right
  have hLo (δ : ℝ) (hδ : 0<δ) (q : ℝ) (hq : q<A) :
      ∀ᶠ n in atTop,q<(Λ n).real (ball p δ∩D) := by
    have hh := actual_native_bishop_source_atom_forces_same_original_horizontal_neighborhood_area
      F hr hα hX hJJ hPos hO hι hK hKO id b ρ hρ ν hWeak p hp δ hδ q hq
    exact hh.mono (fun n hn=>by rw [hCoBall]; exact hn)
  have hUp (q : ℝ) (hq : A<q) : ∃ δ>0,∀ᶠ n in atTop,(Λ n).real (ball p δ∩D)<q := by
    obtain ⟨δ,hδ,hT⟩ :=
      actual_native_bishop_original_horizontal_small_neighborhood_under_any_upper_atom_threshold
        F hr hα hX hJJ hPos hO hι hK hKO id b ρ hρ ν hSupp hWeak p hp q hq
    exact ⟨δ,hδ,hT.mono (fun n hn=>by rw [hCoBall]; exact hn)⟩
  refine ⟨hE,hNon,?_⟩
  intro f hf
  let Q := fun R δ n=>∫ x in (ball p δ∩D) \ (T n '' W R),f x*H n x
  refine ⟨?_,(tendsto_const_nhds.sub hEa).const_mul (f p)⟩
  intro R
  let V := fun n=>T n '' W R
  have hVM (n : ℕ) : MeasurableSet (V n) := ((hNative R).2.1 n).1
  have hVS (n : ℕ) : V n⊆D := ((hNative R).2.1 n).2
  have hLim : Tendsto (fun n=>(Λ n).real (V n)) atTop (𝓝 ((e R).toReal)) :=
    ((hNative R).2.2).congr (fun n=>(hCo n (V n) (hVM n) (hVS n)).symm)
  have hIn (δ : ℝ) (hδ : 0<δ) : ∀ᶠ n in atTop,V n⊆ball p δ∩D :=
    native_hofer_cayley_exhaustion_images_shrink_to_same_original_center hr b ρ hρ hScale p hCenter R δ hδ
  obtain ⟨hL,hU⟩ := native_hofer_circle_local_defect_tests_liminf_limsup_shrink_to_same_value
    Λ hFin hC hCapN D hD p A ((e R).toReal) V hVM hIn hLim hLo hUp f hf
  have hLiteral (δ : ℝ) (n : ℕ) :
      (∫ x in (ball p δ∩D) \ V n,f x ∂(Λ n))=Q R δ n :=
    actual_native_bishop_original_horizontal_weighted_subdomain_is_literal F hr hα hX hPos n _
      ((measurableSet_ball.inter hD).diff (hVM n)) (sdiff_subset.trans inter_subset_right) f
  exact ⟨hL.congr (fun δ=>by congr 1; funext n; exact hLiteral δ n),
    hU.congr (fun δ=>by congr 1; funext n; exact hLiteral δ n)⟩

#print axioms actual_native_bishop_original_horizontal_weighted_subdomain_is_literal
#print axioms actual_native_bishop_same_circle_atom_local_horizontal_defect_iterated_weighted_limits
end CannasHarness.Smooth.Ch11HoferNativeBubble

