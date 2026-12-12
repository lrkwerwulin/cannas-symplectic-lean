import CannasHarness.Chapter11HoferNativeBishopRescaledFamily
import CannasHarness.Chapter11HoferNativeCayleyCharacteristicBudget
import CannasHarness.Chapter11HoferNativeCayleyBoundarySubsequence

/-! A given Bishop disk family, at its actual Cayley centers and scales.
Shift each disk by its actual boundary height minus the common desired
height, so all genuine characteristic traces have one fixed height.
No divergent weighted interior selection is used in the boundary case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 930000
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

def nativeHoferBishopCayleyProjection (F : NativeFixedCharacteristicBishopFamily α R J r ι K)
    (b : ℕ→P) (ρ : ℕ→ℝ) (n : ℕ) : P→M :=
  nativeCayleyProjection (F.projection n) r (ρ n) (nativeCayleyRadialDir (b n))

def nativeHoferBishopCayleyFixedHeight (F : NativeFixedCharacteristicBishopFamily α R J r ι K)
    (b : ℕ→P) (ρ : ℕ→ℝ) (a₀ : ℝ) (n : ℕ) : P→ℝ :=
  nativeCayleyHeight (F.height n) r (ρ n) (nativeCayleyRadialDir (b n)) (F.boundaryHeight n-a₀)

omit [IsManifold IE ∞ M] in
theorem actual_native_bishop_Cayley_closed_left_maps_true_disk
    (hr : 0<r) (ρ : ℝ) (hρ : 0<ρ) (b : P) :
    MapsTo (nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b)) {z : P|z.1≤0} (nativeHoferRoundClosedDisk r) := by
  intro z hz
  rcases lt_or_eq_of_le (show z.1≤0 from hz) with hn|he
  · exact native_hofer_round_disk_subset_closed r
      ((native_cayley_cartesian_bijective_open hr hρ _ (native_cayley_radial_dir_unit b)).mapsTo hn)
  · have h := ((native_cayley_cartesian_bijective_boundary hr hρ _ (native_cayley_radial_dir_unit b)).mapsTo he).1
    exact (show nativeHoferRadiusSq _=r^2 from h).le

theorem actual_native_bishop_Cayley_smooth_fixed_height_closed_left
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (a₀ : ℝ) (hρ : ∀ n,0<ρ n) (n : ℕ) :
    ContMDiffOn IP IE ∞ (nativeHoferBishopCayleyProjection F b ρ n) {z : P|z.1≤0} ∧
    ContDiffOn ℝ ∞ (nativeHoferBishopCayleyFixedHeight F b ρ a₀ n) {z : P|z.1≤0} := by
  let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  have hIm : MapsTo T {z : P|z.1≤0} (F.neighborhood n) :=
    (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ n) (hρ n) (b n)).mono_right
      (F.roundClosed_subset n)
  have hT : ContDiffOn ℝ ∞ T {z : P|z.1≤0} := (native_cayley_cartesian_chart_smooth _ _ _).mono
    (fun _ hz=>native_cayley_denominator_ne_zero (native_cayley_scale_pos hr (hρ n)).le hz)
  exact ⟨(F.projection_smooth n).comp hT.contMDiffOn hIm,
    ((F.height_smooth n).comp hT hIm).sub contDiffOn_const⟩

theorem actual_native_bishop_Cayley_fixed_height_trace_CR_energy
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (a₀ : ℝ) (hρ : ∀ n,0<ρ n)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hK : IsCompact K) (hKV : K⊆V) :
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    cap<(∞:ℝ≥0∞) ∧ ∀ n,
      let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
      let u := nativeHoferBishopCayleyProjection F b ρ n
      let a := nativeHoferBishopCayleyFixedHeight F b ρ a₀ n
      (∀ z : P,z.1<0→CylindricalCRAt α R (J (u z)) u a z) ∧
      (∀ z : P,z.1=0→a z=a₀ ∧ u z=ι (F.filling n (T z)) ∧ F.filling n (T z)∈K) ∧
      actualOpenDomainHoferEnergy α u a {z : P|z.1<0}=
        ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection n) r) ∧
      ∀ S : Set P,S⊆{z : P|z.1<0}→actualOpenDomainHoferEnergy α u a S≤cap := by
  obtain ⟨_,hFin,hAll⟩ := actual_native_cayley_characteristic_boundary_half_plane_budget α hα R hR J hJ₂ hJ
    ι hV hι hK hKV F.projection F.height F.filling F.neighborhood (fun _=>r) F.boundaryHeight ρ
    (fun n=>F.boundaryHeight n-a₀) (fun n=>nativeCayleyRadialDir (b n)) (fun _=>hr) hρ
    (fun n=>native_cayley_radial_dir_unit (b n)) F.isOpen_neighborhood F.roundClosed_subset
    F.projection_smooth F.height_smooth F.filling_smooth F.disk_CR F.disk_constant_height
    F.filling_injective F.filling_image F.boundary_filling
  refine ⟨hFin,fun n=>?_⟩
  obtain ⟨hCR,hTrace,_,_,hEq,hCap⟩ := hAll n
  refine ⟨hCR,?_,hEq,hCap⟩
  intro z hz
  obtain ⟨hA,hU,hK⟩ := hTrace z hz
  exact ⟨hA.trans (by ring),hU,hK⟩

#print axioms actual_native_bishop_Cayley_closed_left_maps_true_disk
#print axioms actual_native_bishop_Cayley_smooth_fixed_height_closed_left
#print axioms actual_native_bishop_Cayley_fixed_height_trace_CR_energy
end CannasHarness.Smooth.Ch11HoferNativeBubble
