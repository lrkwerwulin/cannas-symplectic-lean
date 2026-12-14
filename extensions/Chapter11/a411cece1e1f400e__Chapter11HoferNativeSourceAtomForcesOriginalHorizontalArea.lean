import CannasHarness.Chapter11HoferNativeNormalizedExteriorHarmonicPeak
import CannasHarness.Chapter11HoferNativeOriginalHarmonicBoundaryAreaPairing
import CannasHarness.Chapter11HoferNativeBishopLocalWeakMeasureAtom

/-! A genuine source-circle action atom forces the same scale-free
lower mass threshold for actual original horizontal dα area in
every fixed original disk neighborhood of its physical seam point.
The harmonic test is fixed *before* taking the original weak limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28500000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "k" => nativeHoferTurn

private theorem native_hofer_positive_unit_test_finite_integrable
    (ξ : Measure P) [IsFiniteMeasure ξ] (w : P→ℝ) (hw : Continuous w)
    (hW : ∀ x,0≤w x ∧ w x≤1) : Integrable w ξ :=
  (integrable_const (1:ℝ)).mono' hw.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (hW x).1]; exact (hW x).2))

private theorem native_hofer_positive_unit_test_circle_atom_lower
    (ξ : Measure P) [IsFiniteMeasure ξ] (w : P→ℝ) (hw : Continuous w)
    (hW : ∀ x,0≤w x ∧ w x≤1) (p : P) (hP : w p=1) :
    ξ.real {p}≤∫ x,w x ∂ξ := by
  let g := ({p}:Set P).indicator (fun _=>(1:ℝ))
  have hg : Integrable g ξ := (integrable_const _).indicator (measurableSet_singleton p)
  have hL (y : P) : g y≤w y := by
    by_cases h : y=p
    · subst y
      change ({p}:Set P).indicator (fun _ : P=>(1:ℝ)) p≤w p
      simp [hP]
    · change ({p}:Set P).indicator (fun _ : P=>(1:ℝ)) y≤w y
      rw [indicator_of_notMem (show y∉({p}:Set P) from h)]
      exact (hW y).1
  have h := integral_mono hg (native_hofer_positive_unit_test_finite_integrable ξ w hw hW) hL
  simpa only [g,integral_indicator (measurableSet_singleton p),setIntegral_const,smul_eq_mul,mul_one] using h

private theorem native_hofer_positive_unit_test_integral_upper_neighborhood
    (ξ : Measure P) [IsFiniteMeasure ξ] (w : P→ℝ) (hw : Continuous w)
    (hW : ∀ x,0≤w x ∧ w x≤1) (V D : Set P) (hV : MeasurableSet V)
    (hD : ∀ᵐ x ∂ξ,x∈D) (κ : ℝ) (hκ : 0≤κ)
    (hOff : ∀ x∈D,x∉V→w x≤κ) :
    (∫ x,w x ∂ξ)≤ξ.real V+κ*ξ.real univ := by
  let g := V.indicator (fun _ : P=>(1:ℝ))
  have hg : Integrable g ξ := (integrable_const _).indicator hV
  have hComp : w≤ᵐ[ξ] (fun x=>g x+κ) := by
    filter_upwards [hD] with x hx
    change w x≤V.indicator (fun _ : P=>(1:ℝ)) x+κ
    by_cases h : x∈V
    · rw [indicator_of_mem h]
      linarith [(hW x).2]
    · rw [indicator_of_notMem h,zero_add]
      exact hOff x hx h
  have h := integral_mono_ae (native_hofer_positive_unit_test_finite_integrable ξ w hw hW)
    (hg.add (integrable_const κ)) hComp
  have hG : (∫ x,g x ∂ξ)=ξ.real V := by
    change (∫ x,V.indicator (fun _ : P=>(1:ℝ)) x ∂ξ)=_
    rw [integral_indicator hV,setIntegral_const,smul_eq_mul,mul_one]
  change (∫ x,w x ∂ξ)≤(∫ x,g x+κ ∂ξ) at h
  rw [integral_add hg (integrable_const κ),hG,integral_const,smul_eq_mul,mul_comm (ξ.real univ) κ] at h
  exact h

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_source_atom_forces_same_original_horizontal_neighborhood_area
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hK : IsCompact K) (hKU : K⊆U)
    (m : ℕ→ℕ) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (ν : Measure P) [IsFiniteMeasure ν]
    (hWeak : nativeHoferCircleActionWeakLimit
      (fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n))
        (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)))) ν)
    (p : P) (hp : p∈nativeRoundBoundary r) (δ : ℝ) (hδ : 0<δ)
    (q : ℝ) (hq : q<ν.real {p}) :
    ∀ᶠ n in atTop,q<
      ∫ x in ball p δ∩nativeHoferRoundDisk r,
         nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection (m n)) x := by
  let C := nativeFixedCharacteristicContactArea α ι K
  let D := nativeHoferRoundDisk r
  let Uδ := ball p δ
  let A := ν.real {p}
  let κ := (A-q)/(4*(C+1))
  let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))
  let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n)) (e n)
  let f := fun n=>nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection (m n))
  let Λ := fun n=>nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection (m n)) r
  have hA := fun n=>actual_native_bishop_original_disk_horizontal_area_measure_whole_cap
    F hr hα hX hPos hU hι hK hKU (m n)
  have hC : 0≤C := (hA 0).1
  have hGap : 0<A-q := sub_pos.mpr hq
  have hκ : 0<κ := by dsimp [κ]; positivity
  have hSmall : κ*C≤(A-q)/4 := by
    have hD : 0<C+1 := by linarith
    have hr' : C/(C+1)≤1 := (div_le_iff₀ hD).mpr (by linarith)
    calc
      κ*C=((A-q)/4)*(C/(C+1)) := by dsimp [κ]; field_simp [hD.ne']
      _≤(A-q)/4 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr' (by positivity)
  have hCap (n : ℕ) : (Λ n).real univ≤C := by
    have hA' : Λ n univ≤ENNReal.ofReal C := (hA n).2.2.2
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA'
    rwa [ENNReal.toReal_ofReal hC] at h
  have hΛ (n : ℕ) : ∀ᵐ x ∂(Λ n),x∈D := by
    apply ae_iff.mpr
    have hMD : MeasurableSet D := (native_hofer_round_disk_isOpen r).measurableSet
    change ((volume : Measure P).restrict D).withDensity (fun x=>ENNReal.ofReal (f n x)) Dᶜ=0
    rw [withDensity_apply _ hMD.compl,Measure.restrict_restrict hMD.compl,compl_inter_self,
      Measure.restrict_empty,lintegral_zero_measure]
  obtain ⟨j,hOff⟩ := (native_hofer_exterior_radial_peak_uniform_off_point_on_closed_disk hr hp hδ hκ).exists
  let z := nativeHoferExteriorRadialPole p j
  let v := nativeHoferExteriorClosedDiskPeak r z
  let w := fun x=>nativeHoferExteriorPeakCoefficient r z*nativeHoferExteriorDiskTest z x
  let W := nativeHoferExteriorPoleDomain z
  have hz : r<‖z‖ := native_hofer_exterior_radial_pole_is_strictly_outside hr hp j
  obtain ⟨hv,hUnit,hEq⟩ := native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test hr hz
  have hV : v p=1 := native_hofer_exterior_radial_peak_is_one_at_boundary_point hr hp j
  have hOpen : IsOpen W := native_hofer_exterior_pole_domain_open z
  have hDW : nativeHoferRoundClosedDisk r⊆W := native_hofer_exterior_pole_avoids_closed_disk hr hz
  have hS := native_hofer_exterior_disk_test_smooth z
  have hw : ContDiffOn ℝ ∞ w W := contDiffOn_const.mul hS
  have hLap (x : P) (hx : x∈D) : nativeCylinderLaplacian w x=0 := by
    let g := nativeHoferExteriorDiskTest z
    have hEqw : w=fun x=>nativeHoferExteriorPeakCoefficient r z*g x+(0:ℝ)*g x+0 := by
      funext x
      simp [w,g]
    have hxW := hDW (native_hofer_round_disk_subset_closed r hx)
    rw [hEqw,native_hofer_actual_laplacian_linear g g _ _ _ hOpen hS hS x hxW,
      native_hofer_exterior_disk_test_true_laplacian_zero z x hxW]
    simp
  have hPair (n : ℕ) : (∫ x,v x ∂(Λ n))=∫ x,v x ∂(μ n) :=
    actual_native_bishop_original_harmonic_test_integrals_equal F hr hα hX hJJ hPos
      (m n) (b n) (hρ n) v w hv hEq hOpen hDW hw hLap
  have hLower : A≤∫ x,v x ∂ν := native_hofer_positive_unit_test_circle_atom_lower ν v hv hUnit p hV
  have hF : Tendsto (fun n=>∫ x,v x ∂(μ n)) atTop (𝓝 (∫ x,v x ∂ν)) :=
    hWeak v hv (fun x=>(hUnit x).1) (fun x=>(hUnit x).2)
  have hM : (q+A)/2<(∫ x,v x ∂ν) := by linarith
  filter_upwards [hF.eventually (Ioi_mem_nhds hM)] with n hn
  letI : IsFiniteMeasure (Λ n) := (hA n).2.1
  have hUpper : (∫ x,v x ∂(Λ n))≤(Λ n).real Uδ+κ*(Λ n).real univ :=
    native_hofer_positive_unit_test_integral_upper_neighborhood (Λ n) v hv hUnit Uδ D
      measurableSet_ball (hΛ n) κ hκ.le
      (fun x hx hn' => hOff x (native_hofer_round_disk_subset_closed r hx)
        (le_of_not_gt hn'))
  have hκC : κ*(Λ n).real univ≤(A-q)/4 :=
    (mul_le_mul_of_nonneg_left (hCap n) hκ.le).trans hSmall
  have hL : q<(Λ n).real Uδ := by
    rw [hPair n] at hUpper
    have hn' : (q+A)/2<(∫ x,v x ∂(μ n)) := hn
    linarith
  obtain ⟨hNN,hMeasure⟩ := actual_native_bishop_original_disk_horizontal_area_measure_subdomain
    F hr hα hX hPos (m n) Uδ measurableSet_ball
  have hVal : (Λ n).real Uδ=∫ x in Uδ∩D,f n x := by
    rw [measureReal_def,show Λ n Uδ=ENNReal.ofReal (∫ x in Uδ∩D,f n x) from hMeasure,
      ENNReal.toReal_ofReal hNN]
  exact hVal ▸ hL

#print axioms actual_native_bishop_source_atom_forces_same_original_horizontal_neighborhood_area
end CannasHarness.Smooth.Ch11HoferNativeBubble

