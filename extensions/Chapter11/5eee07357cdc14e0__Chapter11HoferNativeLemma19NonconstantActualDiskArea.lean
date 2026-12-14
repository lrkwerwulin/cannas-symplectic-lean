import CannasHarness.Chapter11HoferNativeBishopOriginalDiskPoisson
import CannasHarness.Chapter11HoferNativeStrictPositiveEndPeriodicOrbit

/-! The actual nonconstant closed-disk premise of Hofer's Lemma 19
supplies an open-disk witness and strictly positive true contact
area. Unit cutoff does not add a vertical contribution. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem native_hofer_original_round_disk_convex
    {r : ℝ} (hr : 0<r) : Convex ℝ (nativeHoferRoundDisk r) := by
  let e := Complex.equivRealProdCLM.symm
  have h : nativeHoferRoundDisk r=e ⁻¹' ball (0:ℂ) r := by
    ext z
    change nativeHoferRadiusSq z<r^2 ↔ dist (e z) 0<r
    rw [native_round_radius_sq_of_prod,dist_zero_right]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le)
  rw [h]
  exact (convex_ball (0:ℂ) r).linear_preimage e.toLinearEquiv.toLinearMap

theorem actual_native_bishop_nonconstant_closed_round_disk_has_original_open_witness
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r) (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y)) :
    ∃ x∈nativeHoferRoundDisk r,∃ y∈nativeHoferRoundDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y) := by
  let f := fun x : P=>(F.height n x,F.projection n x)
  let D := nativeHoferRoundDisk r
  let C := nativeHoferRoundClosedDisk r
  change ∃ x∈D,∃ y∈D,f x≠f y
  by_contra hn
  have h0 : (0:P)∈D := by
    change nativeHoferRadiusSq (0:P)<r^2
    simpa [nativeHoferRadiusSq] using sq_pos_of_pos hr
  have hEq (y : P) (hy : y∈D) : f y=f 0 := by
    by_contra h
    exact hn ⟨y,hy,0,h0,h⟩
  have hCont : ContinuousOn f C := by
    have hf : ContinuousOn f (F.neighborhood n) :=
      (F.height_smooth n).continuousOn.prodMk (F.projection_smooth n).continuousOn
    exact hf.mono (F.roundClosed_subset n)
  have hCl (x : P) (hx : x∈C) : f x=f 0 := by
    have hx' : x∈closure D := (native_round_disk_closure hr).symm ▸ hx
    haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx'
    have hA : Tendsto f (𝓝[D] x) (𝓝 (f x)) :=
      (hCont x hx).mono (native_hofer_round_disk_subset_closed r)
    have hMem : ∀ᶠ y in 𝓝[D] x,y∈D := self_mem_nhdsWithin
    have hB : f=ᶠ[𝓝[D] x] (fun _=>f 0) := hMem.mono hEq
    exact tendsto_nhds_unique_of_eventuallyEq hA tendsto_const_nhds hB
  obtain ⟨x,hx,y,hy,hXY⟩ := hNC
  exact hXY ((hCl x hx).trans (hCl y hy).symm)

theorem actual_native_bishop_nonconstant_original_round_disk_positive_signed_action
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y)) :
    0<nativeDiskSignedBoundaryAction α (F.projection n) r := by
  let D := nativeHoferRoundDisk r
  have hD : IsOpen D := native_hofer_round_disk_isOpen r
  have hConn : IsPreconnected D := (native_hofer_original_round_disk_convex hr).isPreconnected
  have hSub : D⊆F.neighborhood n :=
    (native_hofer_round_disk_subset_closed r).trans (F.roundClosed_subset n)
  have hE := actual_hofer_supremum_positive_of_nonconstant α hα X hX (fun p v=>J p v)
    (F.projection n) hD hConn ((F.projection_smooth n).mono hSub)
    (F.height n) ((F.height_smooth n).mono hSub) (F.disk_CR n) (fun p=>map_zero (J p)) hPos
    (actual_native_bishop_nonconstant_closed_round_disk_has_original_open_witness F hr n hNC)
  have hJ := native_horizontal_strict_J_nonnegative α J hPos
  have hEq := (actual_native_disk_hofer_energy_eq_signed_boundary α hα X hX (fun p v=>J p v)
    (F.projection n) (F.height n) (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n)
    r hr (F.roundClosed_subset n) (F.disk_CR n) hJ (F.boundaryHeight n) (F.disk_constant_height n)).2.1
  rw [hEq] at hE
  exact ENNReal.ofReal_pos.mp hE

theorem actual_native_bishop_original_horizontal_integral_eq_signed_action
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X) (n : ℕ) :
    (∫ z in nativeHoferRoundDisk r,
        nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n) z ∂volume)=
      nativeDiskSignedBoundaryAction α (F.projection n) r := by
  have hS := (actual_native_disk_cutoff_real_stokes α hα (F.projection n) (F.height n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n)
    r hr (F.roundClosed_subset n) (F.boundaryHeight n) (F.disk_constant_height n) unitHoferCutoff).2
  rw [show unitHoferCutoff.toFun (F.boundaryHeight n)=(1:ℝ) from rfl,one_mul] at hS
  refine Eq.trans ?_ hS
  exact setIntegral_congr_fun (native_hofer_round_disk_isOpen r).measurableSet
    (fun z hz=>actual_native_bishop_original_disk_horizontal_eq_unit_density F hα hX n z hz)

theorem actual_native_bishop_original_horizontal_is_literal_contact_exterior_pair
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X) (n : ℕ) (z : P)
    (hz : z∈nativeHoferRoundDisk r) :
    let u := F.projection n
    nativeHalfHorizontalDensity α X (fun p v=>J p v) u z=
      Form.eval₂ (Form.exteriorDerivative α) (u z)
        (mfderiv IP IE u z domainS) (mfderiv IP IE u z domainT) := by
  let u := F.projection n
  have hUnit : actualCutoffPullback α u (F.height n) unitHoferCutoff.toFun=Form.pullback u α := by
    funext y
    simp [actualCutoffPullback,unitHoferCutoff]
  change nativeHalfHorizontalDensity α X (fun p v=>J p v) u z=_
  calc
    _=actualHoferDensity α u (F.height n) unitHoferCutoff.toFun z :=
      actual_native_bishop_original_disk_horizontal_eq_unit_density F hα hX n z hz
    _=_ := by
      unfold actualHoferDensity
      rw [hUnit]
      exact native_actual_characteristic_surface_density α hα u (F.isOpen_neighborhood n)
        (F.projection_smooth n) z (F.roundClosed_subset n (native_hofer_round_disk_subset_closed r hz))

#print axioms native_hofer_original_round_disk_convex
#print axioms actual_native_bishop_nonconstant_closed_round_disk_has_original_open_witness
#print axioms actual_native_bishop_nonconstant_original_round_disk_positive_signed_action
#print axioms actual_native_bishop_original_horizontal_integral_eq_signed_action
#print axioms actual_native_bishop_original_horizontal_is_literal_contact_exterior_pair
end CannasHarness.Smooth.Ch11HoferNativeBoundary
