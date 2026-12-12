import CannasHarness.Chapter11HoferNativeCayleySeamTrueOutwardScale

/-! The normalized height subtracts only a constant. Its actual
positive-s Cayley derivative is the original outward height
derivative multiplied by the precise degenerate conformal scale. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Complex Metric Function Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel

def nativeHoferOriginalOutwardHeightJet (r : ℝ) (a : P→ℝ) (x : P) : ℝ :=
  fderiv ℝ a x (nativeHoferRoundOutwardUnit r x)

theorem actual_native_Cayley_seam_height_derivative_exact_outward_scale
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1)
    (z : P) (hz : z.1=0) (a : P→ℝ) (shift : ℝ)
    (ha : DifferentiableAt ℝ a (nativeCayleyDiskChart r ρ q z)) :
    fderiv ℝ (fun x=>a (nativeCayleyDiskChart r ρ q x)-shift) z domainS=
      nativeHoferCayleySeamNormalFactor r ρ z.2 *
        nativeHoferOriginalOutwardHeightJet r a (nativeCayleyDiskChart r ρ q z) := by
  let T := nativeCayleyDiskChart r ρ q
  let fac := nativeHoferCayleySeamNormalFactor r ρ z.2
  let ν := nativeHoferRoundOutwardUnit r (T z)
  have hT := native_cayley_left_hasFDerivAt hr hρ q z hz.le
  have hR : fderiv ℝ T z domainS=fac • ν :=
    (actual_native_Cayley_seam_first_axis_is_positive_outward_unit hr hρ q hq z hz).2.2.2.2.2
  have hD := ((ha.hasFDerivAt.comp z hT).sub_const shift).fderiv
  have hDs := congrArg (fun L : P→L[ℝ]ℝ=>L domainS) hD
  change fderiv ℝ (nativeCayleyDiskChart r ρ q) z domainS=fac • ν at hR
  change fderiv ℝ (fun x=>a (T x)-shift) z domainS=fac*(fderiv ℝ a (T z) ν)
  refine hDs.trans ?_
  change fderiv ℝ a (T z) ((nativeCayleyProdMultiplier _) domainS)=_
  rw [←hT.fderiv,hR,map_smul,smul_eq_mul]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_seam_original_outward_height_scale
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ) (z : P) (hz : z.1=0) :
    fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) z domainS=
      nativeHoferCayleySeamNormalFactor r (ρ n) z.2 *
        nativeHoferOriginalOutwardHeightJet r (F.height n)
          (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z) := by
  let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  have hMem : T z∈F.neighborhood n := F.roundClosed_subset n
    (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ n) (hρ n) (b n) hz.le)
  have hA := ((F.height_smooth n (T z) hMem).contDiffAt
    ((F.isOpen_neighborhood n).mem_nhds hMem)).differentiableAt (by simp)
  exact actual_native_Cayley_seam_height_derivative_exact_outward_scale hr (hρ n)
    (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n)) z hz
    (F.height n) (F.boundaryHeight n-height) hA

theorem actual_native_bishop_Cayley_seam_height_sign_and_exact_quantitative_threshold
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ) (z : P) (hz : z.1=0) :
    let x := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z
    let D := nativeHoferOriginalOutwardHeightJet r (F.height n) x
    let A := fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) z domainS
    (0<A↔0<D) ∧
      ∀ η : ℝ,η≤A↔η*(1+(nativeCayleyScale r (ρ n)*z.2)^2)/(ρ n)≤D := by
  let x := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z
  let D := nativeHoferOriginalOutwardHeightJet r (F.height n) x
  let A := fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) z domainS
  let c := 1+(nativeCayleyScale r (ρ n)*z.2)^2
  let fac := nativeHoferCayleySeamNormalFactor r (ρ n) z.2
  have hc : 0<c := by dsimp [c]; positivity
  have hPos : 0<fac := (native_hofer_Cayley_seam_normal_factor_pos_le r (ρ n) z.2 (hρ n)).1
  have hEq : A=fac*D := actual_native_bishop_Cayley_seam_original_outward_height_scale F hr b ρ hρ height n z hz
  change (0<A↔0<D) ∧ ∀ η : ℝ,η≤A↔η*c/(ρ n)≤D
  rw [hEq]
  refine ⟨mul_pos_iff_of_pos_left hPos,?_⟩
  intro η
  change η≤(ρ n/c)*D ↔ η*c/(ρ n)≤D
  rw [div_mul_eq_mul_div₀,le_div_iff₀ hc,div_le_iff₀ (hρ n),mul_comm (ρ n) D]

#print axioms actual_native_Cayley_seam_height_derivative_exact_outward_scale
#print axioms actual_native_bishop_Cayley_seam_original_outward_height_scale
#print axioms actual_native_bishop_Cayley_seam_height_sign_and_exact_quantitative_threshold
end CannasHarness.Smooth.Ch11HoferNativeBoundary
