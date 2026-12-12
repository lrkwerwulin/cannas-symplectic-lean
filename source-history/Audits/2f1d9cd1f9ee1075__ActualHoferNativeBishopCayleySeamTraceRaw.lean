import CannasHarness.Chapter11HoferNativeBishopSameCayleySeamTrace

/-! Exact original normalized pair in the unchanged aligned chart,
the fixed already extracted sigma, and a genuine point of the
original compact characteristic filling image at every covered seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Function Metric Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferNativeBishopCayleySeamTraceRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_same_aligned_Cayley_seam_native_limit
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (p : P) {s t : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height p) s t)
    {V₀ : Set P} (hι : ContMDiffOn IP IE ∞ ι V₀) (hK : IsCompact K) (hKV : K⊆V₀)
    (p₁ p₂ : P) (ε₁ ε₂ : ℝ) (C : Set W) (N : NNReal)
    (hC : IsCompact C) (hCQ : C⊆(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let v (n : ℕ) (z : P) := let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
        Q.symm (F.height n (T z)-(F.boundaryHeight n-height),F.projection n (T z))
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hLeft : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball p₁ ε₁∪ball p₂ ε₂→z.1<0→
      let m := σ n
      let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
      let y := (F.height m (T z)-(F.boundaryHeight m-height),F.projection m (T z))
      y∈Q.target ∧ Q.symm y∈C) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let y (n : ℕ) (z : P) := let m := σ n
      let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
      (F.height m (T z)-(F.boundaryHeight m-height),F.projection m (T z))
    ∀ z∈ball p₁ ε₁∪ball p₂ ε₂,z.1=0→
      (∀ n,y n z∈Q.target ∧ Q.symm (y n z)∈C) ∧
      Tendsto (fun n=>y n z) atTop (𝓝 (Q (g z))) ∧
      ∃ k∈K,Q (g z)=(height,ι k) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  obtain ⟨hCoverage,hConv,hTrace⟩ :=
    actual_native_bishop_same_Cayley_C1_limit_has_native_seam_trace
      F hr b ρ height hρ Q hι hK hKV p₁ p₂ ε₁ ε₂ C N hC hCQ σ g D hLim
      (fun n z hz=>hLeft n z hz.1 hz.2)
  dsimp only
  intro z hz hzero
  have hc : z∈(ball p₁ ε₁∪ball p₂ ε₂)∩nativeHoferCRClosedLeft := ⟨hz,hzero.le⟩
  obtain ⟨ha,k,hk,hu⟩ := hTrace z hz hzero
  exact ⟨fun n=>⟨(hCoverage z hc n).1,(hCoverage z hc n).2.1⟩,hConv z hc,⟨k,hk,Prod.ext ha hu.symm⟩⟩

#print axioms actual_same_aligned_Cayley_seam_native_limit
end ActualHoferNativeBishopCayleySeamTraceRaw
