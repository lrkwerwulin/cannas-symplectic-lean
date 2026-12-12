import CannasHarness.Chapter11HoferNativeBishopCayleyOriginalWindowsNoExit

/-! A fixed true seam point of the original Cayley sequence gives
actual filling points in the original compact K. Extract from an
arbitrary already selected original subsequence without replacing
the original disks, scales, directions or fixed seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Metric Function Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

def nativeHoferBishopCayleyFillingSeed (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (b : ℕ→P) (ρ : ℕ→ℝ) (z : P) (n : ℕ) : P :=
  F.filling n (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)

theorem actual_native_bishop_Cayley_filling_seed_is_original_native_trace
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (z : P) (hz : z.1=0) (height : ℝ) (n : ℕ) :
    let k := nativeHoferBishopCayleyFillingSeed F b ρ z n
    k∈K ∧
      (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)=
        (height,ι k) := by
  have h := actual_native_cayley_boundary_trace hr (hρ n) (nativeCayleyRadialDir (b n))
    (native_cayley_radial_dir_unit (b n)) (F.projection n) ι (F.filling n) (F.height n)
    (F.boundaryHeight n) (F.boundaryHeight n-height) K (F.filling_image n)
    (F.disk_constant_height n) (F.boundary_filling n) z hz
  exact ⟨h.2.2.2,Prod.ext (h.2.1.trans (by ring)) h.2.2.1⟩

theorem actual_native_bishop_Cayley_compact_filling_seed_strict_refinement
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (z : P) (hz : z.1=0) (height : ℝ)
    (hK : IsCompact K) (hι : ContinuousOn ι K) (μ : ℕ→ℕ) (hμ : StrictMono μ) :
    let k := nativeHoferBishopCayleyFillingSeed F b ρ z
    let y n := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,
      nativeHoferBishopCayleyProjection F b ρ n z)
    ∃ (τ : ℕ→ℕ) (c : P),StrictMono τ ∧ StrictMono (μ∘τ) ∧ c∈K ∧
      (∀ n,k (μ (τ n))∈K ∧ y (μ (τ n))=(height,ι (k (μ (τ n))))) ∧
      Tendsto (fun n=>k (μ (τ n))) atTop (𝓝[K] c) ∧
      Tendsto (fun n=>y (μ (τ n))) atTop (𝓝 (height,ι c)) := by
  let k := nativeHoferBishopCayleyFillingSeed F b ρ z
  let y n := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,
    nativeHoferBishopCayleyProjection F b ρ n z)
  have hRow (n : ℕ) : k n∈K ∧ y n=(height,ι (k n)) :=
    actual_native_bishop_Cayley_filling_seed_is_original_native_trace F hr b ρ hρ z hz height n
  obtain ⟨c,hc,τ,hτ,hLim⟩ := hK.isSeqCompact (show ∀ n,k (μ n)∈K from fun n=>(hRow (μ n)).1)
  have hKLim : Tendsto (fun n=>k (μ (τ n))) atTop (𝓝[K] c) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLim,Eventually.of_forall (fun n=>(hRow (μ (τ n))).1)⟩
  have hI : Tendsto (fun n=>ι (k (μ (τ n)))) atTop (𝓝 (ι c)) := (hι c hc).tendsto.comp hKLim
  have hProd : Tendsto (fun n=>(height,ι (k (μ (τ n))))) atTop (𝓝 (height,ι c)) :=
    tendsto_const_nhds.prodMk_nhds hI
  refine ⟨τ,c,hτ,hμ.comp hτ,hc,fun n=>hRow (μ (τ n)),hKLim,?_⟩
  exact hProd.congr' (Eventually.of_forall (fun n=>(hRow (μ (τ n))).2.symm))

#print axioms actual_native_bishop_Cayley_filling_seed_is_original_native_trace
#print axioms actual_native_bishop_Cayley_compact_filling_seed_strict_refinement
end CannasHarness.Smooth.Ch11HoferNativeBoundary
