import CannasHarness.Chapter11HoferNativeBishopOriginalRoundOutwardFlux

/-! Check the literal same original seam maps with coordinate axes
(1,0) and exact denominator including r and ρ. Keep the signed
one-disk assertion, the genuine sequence criterion, and the
original circular integral bound as separate facts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27500000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Metric Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferOriginalCayleyOutwardHeightScaleRaw
local notation "P" => ℝ×ℝ
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_same_original_seam_outward_scale_and_flux_are_not_same_lower_bound
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r) (hα : α.IsSmooth)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (h0 : Tendsto ρ atTop (𝓝 0))
    (height : ℝ) (z : ℕ→P) (hz : ∀ n,(z n).1=0)
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hK : IsCompact K) (hKV : K⊆V) :
    let T n := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let x n := T n (z n)
    let a n := fun w=>F.height n (T n w)-(F.boundaryHeight n-height)
    let A n := fderiv ℝ (a n) (z n) (1,0)
    let D n := fderiv ℝ (F.height n) (x n) (r⁻¹ • x n)
    let bden n := 1+(ρ n/(2*r)*(z n).2)^2
    (∀ n,x n∈nativeRoundBoundary r ∧
      fderiv ℝ (T n) (z n) (1,0)=(ρ n/bden n) • (r⁻¹ • x n) ∧
      A n=(ρ n/bden n)*D n ∧ (0<A n↔0<D n) ∧
      ∀ η : ℝ,η≤A n↔η*bden n/(ρ n)≤D n) ∧
    (∀ L : ℝ,(∀ᶠ n in atTop,|D n|≤L)→Tendsto A atTop (𝓝 0)) ∧
    (∀ η : ℝ,0<η→(∀ᶠ n in atTop,η≤A n)→
      (∀ᶠ n in atTop,η/(ρ n)≤D n) ∧ Tendsto D atTop atTop) ∧
    ∀ n,let Flux := (2*Real.pi*r)*(∫ t in (0:ℝ)..1,
      fderiv ℝ (F.height n) (nativeHoferCircle r t) (r⁻¹ • nativeHoferCircle r t))
    nativeDiskSignedBoundaryAction α (F.projection n) r=Flux ∧
      |Flux|≤nativeFixedCharacteristicContactArea α ι K := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    have hOut := actual_native_Cayley_seam_first_axis_is_positive_outward_unit hr (hρ n)
      (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n)) (z n) (hz n)
    have hScale := actual_native_bishop_Cayley_seam_original_outward_height_scale F hr b ρ hρ height n (z n) (hz n)
    have hThreshold := actual_native_bishop_Cayley_seam_height_sign_and_exact_quantitative_threshold
      F hr b ρ hρ height n (z n) (hz n)
    exact ⟨hOut.1,hOut.2.2.2.2.2,hScale,hThreshold.1,hThreshold.2⟩
  · intro L hL
    exact actual_native_bishop_Cayley_bounded_original_outward_height_dies_in_rescaling
      F hr b ρ hρ h0 height z hz L hL
  · intro η hη hGap
    exact actual_native_bishop_Cayley_positive_normal_gap_requires_original_inverse_scale_growth
      F hr b ρ hρ h0 height z hz η hη hGap
  · intro n
    exact ⟨actual_native_bishop_original_outward_height_flux_is_signed_boundary_action F hr hα n,
      actual_native_bishop_original_outward_height_total_flux_has_characteristic_area_cap F hr hα hV hι hK hKV n⟩

#print axioms actual_same_original_seam_outward_scale_and_flux_are_not_same_lower_bound
end ActualHoferOriginalCayleyOutwardHeightScaleRaw
