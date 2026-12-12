import CannasHarness.Chapter11HoferNativeRoundBoundaryPoissonWeight
import CannasHarness.Chapter11HoferNativeLongitudinalPoisson

/-! The honest inhomogeneity on the given original open round
Bishop disk. Its two signed CR equations yield the actual Euclidean
coordinate Laplacian as the real horizontal dα area density; no
harmonic replacement or cutoff longitudinal summand is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch16LocalExteriorCalculus Ch27ActualPullback
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_disk_horizontal_eq_unit_density
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hα : α.IsSmooth)
    (hX : IsReebVectorField α X) (n : ℕ) (z : P) (hz : z∈nativeHoferRoundDisk r) :
    nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n) z =
      actualHoferDensity α (F.projection n) (F.height n) unitHoferCutoff.toFun z := by
  have hIn := F.roundClosed_subset n (native_hofer_round_disk_subset_closed r hz)
  have hA := ((F.height_smooth n z hIn).contDiffAt
    ((F.isOpen_neighborhood n).mem_nhds hIn)).differentiableAt (by simp)
  have h := actual_hofer_density_identity α hα X hX (J (F.projection n z)) (F.projection n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height n) (fun _=>1)
    z hIn hA (differentiableAt_const (c:=(1:ℝ))) (F.disk_CR n z hz)
  simpa [unitHoferCutoff,nativeHalfHorizontalDensity] using h.symm

theorem actual_native_bishop_original_disk_laplacian_eq_horizontal
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hα : α.IsSmooth)
    (hX : IsReebVectorField α X) (n : ℕ) (z : P) (hz : z∈nativeHoferRoundDisk r) :
    nativeCylinderLaplacian (F.height n) z=
      nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n) z := by
  let a := F.height n
  let u := F.projection n
  let D := nativeHoferRoundDisk r
  let B : PlaneOneCoefficients := actualCutoffPullback α u a unitHoferCutoff.toFun
  have hU := F.isOpen_neighborhood n
  have hzU := F.roundClosed_subset n (native_hofer_round_disk_subset_closed r hz)
  have hB : DifferentiableAt ℝ B z := by
    have he : B=(show PlaneOneCoefficients from Form.pullback (E:=P) u α) := by
      funext w
      simp [B,actualCutoffPullback,unitHoferCutoff]
    rw [he]
    exact (actual_local_pullback_contDiffAt α hα u hU (F.projection_smooth n)
      z hzU).differentiableAt (by simp)
  have hD : IsOpen D := native_hofer_round_disk_isOpen r
  have hT : nativePlaneCoefficient B domainT=ᶠ[𝓝 z] nativeCylinderPartial a domainS := by
    refine mem_of_superset (hD.mem_nhds hz) ?_
    intro w hw
    change nativePlaneCoefficient B domainT w=fderiv ℝ a w domainS
    rw [actual_cutoff_plane_coefficient_eval]
    change 1*Form.eval₁ α (u w) (mfderiv IP IE u w domainT)=_
    rw [one_mul]
    exact (F.disk_CR n w hw).real_s.symm
  have hS : nativePlaneCoefficient B domainS=ᶠ[𝓝 z] -nativeCylinderPartial a domainT := by
    refine mem_of_superset (hD.mem_nhds hz) ?_
    intro w hw
    change nativePlaneCoefficient B domainS w= -(fderiv ℝ a w domainT)
    rw [actual_cutoff_plane_coefficient_eval]
    change 1*Form.eval₁ α (u w) (mfderiv IP IE u w domainS)=_
    rw [one_mul,(F.disk_CR n w hw).real_t,neg_neg]
  have hd := actual_plane_exterior_pair_eq_partial_difference_at B z hB
  have hh := actual_native_bishop_original_disk_horizontal_eq_unit_density F hα hX n z hz
  change nativeHalfHorizontalDensity α X (fun p v=>J p v) u z=
    Form.eval₂ (Form.exteriorDerivative B) z domainS domainT at hh
  rw [hh,hd]
  unfold nativeCylinderLaplacian nativeCylinderPartial
  rw [hT.fderiv_eq,hS.fderiv_eq,fderiv_neg,neg_apply]
  exact (sub_neg_eq_add _ _).symm

theorem actual_native_bishop_original_disk_horizontal_integrable_nonnegative
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ) :
    let f := nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n)
    IntegrableOn f (nativeHoferRoundDisk r) volume ∧
      ∀ z∈nativeHoferRoundDisk r,0≤f z := by
  let D := nativeHoferRoundDisk r
  obtain ⟨hInt,_⟩ := actual_native_disk_cutoff_real_stokes α hα (F.projection n) (F.height n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n) r hr
    (F.roundClosed_subset n) (F.boundaryHeight n) (F.disk_constant_height n) unitHoferCutoff
  refine ⟨hInt.congr_fun (fun z hz=>(actual_native_bishop_original_disk_horizontal_eq_unit_density
    F hα hX n z hz).symm) (native_hofer_round_disk_isOpen r).measurableSet,?_⟩
  intro z _
  unfold nativeHalfHorizontalDensity
  exact hJ _ _ (reebProjection_in_contact_plane α X hX _ _)

#print axioms actual_native_bishop_original_disk_horizontal_eq_unit_density
#print axioms actual_native_bishop_original_disk_laplacian_eq_horizontal
#print axioms actual_native_bishop_original_disk_horizontal_integrable_nonnegative
end CannasHarness.Smooth.Ch11HoferNativeBoundary
