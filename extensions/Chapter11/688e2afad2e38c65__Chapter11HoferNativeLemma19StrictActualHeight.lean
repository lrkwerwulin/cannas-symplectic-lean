import CannasHarness.Chapter11HoferNativeLemma19NonconstantActualDiskArea
import CannasHarness.Chapter11HoferNativeBishopHeightDeficit
import CannasHarness.Chapter11HoferNativeRealPlanarStrongMinimum
import CannasHarness.Chapter11HoferNativeBishopNormalPoissonFatou

/-! True strong interior sign and strict outward (Hopf) sign on
the same actual Bishop disk: positivity is derived from its
nonconstant lift, not stipulated of its derivative. -/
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
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_nonconstant_original_round_height_strict_below_boundary
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (z : P) (hz : z∈nativeHoferRoundDisk r) :
    F.height n z<F.boundaryHeight n := by
  let D := nativeHoferRoundDisk r
  let a := F.height n
  let b := F.boundaryHeight n
  let w := fun y : P=>b-a y
  let H := nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n)
  have hD := native_hofer_round_disk_isOpen r
  have hSub : D⊆F.neighborhood n :=
    (native_hofer_round_disk_subset_closed r).trans (F.roundClosed_subset n)
  have hJ := native_horizontal_strict_J_nonnegative α J hPos
  have hH (y : P) (hy : y∈D) : 0≤H y :=
    (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hJ n).2 y hy
  have hNon (y : P) (hy : y∈D) : 0≤w y := sub_nonneg.mpr
    (actual_native_bishop_original_round_height_le_boundary F hr hα hX hJ n y
      (native_hofer_round_disk_subset_closed r hy))
  have hSmooth : ContDiffOn ℝ ∞ w D :=
    contDiffOn_const.sub ((F.height_smooth n).mono hSub)
  have hLap (y : P) (hy : y∈D) : nativeCylinderLaplacian w y≤0 := by
    have hEq : w=(fun x=> -1*a x+0*a x+b) := by funext x; dsimp [w]; ring
    rw [hEq,native_hofer_actual_laplacian_linear a a (-1) 0 b (F.isOpen_neighborhood n)
      (F.height_smooth n) (F.height_smooth n) y (hSub hy),
      neg_one_mul,zero_mul,add_zero,actual_native_bishop_original_disk_laplacian_eq_horizontal F hα hX n y hy]
    exact neg_nonpos.mpr (hH y hy)
  by_contra hn
  have hZero : w z=0 := le_antisymm (sub_nonpos.mpr (le_of_not_gt hn)) (hNon z hz)
  have hAll := native_hofer_nonnegative_planar_superharmonic_interior_zero_is_constant w
    hD (native_hofer_original_round_disk_convex hr).isPreconnected hSmooth hNon hLap z hz hZero
  have hDa (y : P) (hy : y∈D) : fderiv ℝ a y=0 := by
    have hMem : ∀ᶠ x in 𝓝 y,x∈D := hD.mem_nhds hy
    have he : a=ᶠ[𝓝 y] (fun _ : P=>b) := hMem.mono
      (fun x hx=>Eq.symm (sub_eq_zero.mp (hAll x hx)))
    rw [he.fderiv_eq,fderiv_const_apply]
  have hHZ (y : P) (hy : y∈D) : H y=0 := by
    have hEq : H y=nativeCylinderLaplacian a y :=
      (actual_native_bishop_original_disk_laplacian_eq_horizontal F hα hX n y hy).symm
    rw [hEq]
    have hMem : ∀ᶠ x in 𝓝 y,x∈D := hD.mem_nhds hy
    have hc (v : P) : nativeCylinderPartial a v=ᶠ[𝓝 y] (fun _ : P=>(0:ℝ)) :=
      hMem.mono (fun x hx=>by
        change fderiv ℝ a x v=0
        rw [hDa x hx, zero_apply])
    unfold nativeCylinderLaplacian
    change fderiv ℝ (nativeCylinderPartial a domainS) y domainS+
      fderiv ℝ (nativeCylinderPartial a domainT) y domainT=0
    rw [(hc domainS).fderiv_eq,(hc domainT).fderiv_eq]
    simp
  have hI : (∫ y in D,H y ∂volume)=nativeDiskSignedBoundaryAction α (F.projection n) r :=
    actual_native_bishop_original_horizontal_integral_eq_signed_action F hr hα hX n
  have hzI : (∫ y in D,H y ∂volume)=0 := by
    calc
      _=(∫ (_ : P) in D,(0:ℝ) ∂volume) := setIntegral_congr_fun hD.measurableSet hHZ
      _=_ := integral_zero P ℝ
  exact (ne_of_gt (actual_native_bishop_nonconstant_original_round_disk_positive_signed_action
    F hr hα hX hPos n hNC)) (hI.symm.trans hzI)

theorem actual_native_bishop_nonconstant_original_round_strict_outward_height
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (p : P) (hp : p∈nativeRoundBoundary r) :
    0<nativeHoferOriginalOutwardHeightJet r (F.height n) p := by
  let D := nativeHoferRoundDisk r
  let μ := (volume : Measure P).restrict D
  let H := nativeHalfHorizontalDensity α X (fun q v=>J q v) (F.projection n)
  let W := fun y=>nativeHoferRoundBoundaryPoissonWeight r p y*H y
  have hm := (native_hofer_round_disk_isOpen r).measurableSet
  have hJ := native_horizontal_strict_J_nonnegative α J hPos
  have hBound := actual_native_bishop_original_disk_outward_poisson_fatou_lower F hr hα hX hJ n p hp
  have hH := (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hJ n).2
  have hW0 : 0≤ᵐ[μ] W := by
    filter_upwards [ae_restrict_mem hm] with y hy
    exact mul_nonneg (native_hofer_round_boundary_poisson_weight_positive hr hp hy).le (hH y hy)
  have hI : 0<(∫ y,W y ∂μ) := by
    by_contra h
    have hZ : (∫ y,W y ∂μ)=0 := le_antisymm (le_of_not_gt h) (integral_nonneg_of_ae hW0)
    have hWae : W=ᵐ[μ] (0 : P→ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae hW0 hBound.1).mp hZ
    have hHae : H=ᵐ[μ] (0 : P→ℝ) := by
      filter_upwards [hWae,ae_restrict_mem hm] with y hy hyD
      exact (mul_eq_zero.mp (show nativeHoferRoundBoundaryPoissonWeight r p y*H y=0 from hy)).resolve_left
        (native_hofer_round_boundary_poisson_weight_positive hr hp hyD).ne'
    have hIH : (∫ y,H y ∂μ)=0 := (integral_congr_ae hHae).trans (integral_zero' P ℝ)
    have hAction := actual_native_bishop_nonconstant_original_round_disk_positive_signed_action F hr hα hX hPos n hNC
    rw [←actual_native_bishop_original_horizontal_integral_eq_signed_action F hr hα hX n] at hAction
    exact (ne_of_gt hAction) hIH
  exact hI.trans_le hBound.2.1

#print axioms actual_native_bishop_nonconstant_original_round_height_strict_below_boundary
#print axioms actual_native_bishop_nonconstant_original_round_strict_outward_height
end CannasHarness.Smooth.Ch11HoferNativeBoundary
