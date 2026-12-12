import CannasHarness.Chapter11HoferNativeBishopCayleyCompactCoreSeamCoverage

/-! Genuine fixed-height and fixed characteristic-disk image trace of
the same locally convergent reflected Cayley sequence. At the seam
each lifted point is proved to be the original native point before
taking its limit. No reflection of the native target or new selection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Function Metric Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_Cayley_C1_limit_has_native_seam_trace
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ) (hρ : ∀ n,0<ρ n)
    (Q : OpenPartialHomeomorph W (ℝ×M))
    {V₀ : Set P} (hι : ContMDiffOn IP IE ∞ ι V₀) (hK : IsCompact K) (hKV : K⊆V₀)
    (p₁ p₂ : P) (ε₁ ε₂ : ℝ) (C : Set W) (N : NNReal)
    (hC : IsCompact C) (hCQ : C⊆Q.source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRTwoWindowC1Limit p₁ p₂ ε₁ ε₂ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hLeft : let V := ball p₁ ε₁∪ball p₂ ε₂
      ∀ n z,z∈V∩nativeHoferCROpenLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)
      y∈Q.target ∧ Q.symm y∈C) :
    let V := ball p₁ ε₁∪ball p₂ ε₂
    let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
    let y := fun n z=>(nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
      nativeHoferBishopCayleyProjection F b ρ (σ n) z)
    (∀ z∈V∩nativeHoferCRClosedLeft,∀ n,y n z∈Q.target ∧ Q.symm (y n z)∈C ∧
      Q (nativeHoferEvenOddExtension (v (σ n)) z)=y n z) ∧
    (∀ z∈V∩nativeHoferCRClosedLeft,Tendsto (fun n=>y n z) atTop (𝓝 (Q (g z)))) ∧
    ∀ z∈V,z.1=0→(Q (g z)).1=height ∧ (Q (g z)).2∈ι '' K := by
  let V := ball p₁ ε₁∪ball p₂ ε₂
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let y := fun n z=>(nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
    nativeHoferBishopCayleyProjection F b ρ (σ n) z)
  have hV : IsOpen V := isOpen_ball.union isOpen_ball
  have hClosed : V⊆closedBall p₁ ε₁∪closedBall p₂ ε₂ :=
    fun _ hz=>hz.elim (fun h=>Or.inl (ball_subset_closedBall h)) (fun h=>Or.inr (ball_subset_closedBall h))
  have hIn (z : P) (hz : z∈V) : g z∈Q.source := hCQ (hz.elim
    (fun h=>hLim.first.values_in_range (ball_subset_closedBall h))
    (fun h=>hLim.second.values_in_range (ball_subset_closedBall h)))
  have hLift (z : P) (hz : z∈V∩nativeHoferCRClosedLeft) (n : ℕ) :
      y n z∈Q.target ∧ Q.symm (y n z)∈C ∧ Q (nativeHoferEvenOddExtension (v (σ n)) z)=y n z := by
    obtain ⟨hT,hChart⟩ := actual_native_bishop_Cayley_compact_chart_core_covers_seam
      F hr b ρ height hρ (σ n) Q hV hC hCQ (hLeft n) z hz
    refine ⟨hT,hChart,?_⟩
    rw [native_hofer_even_odd_left _ hz.2]
    exact Q.right_inv hT
  have hConv (z : P) (hz : z∈V∩nativeHoferCRClosedLeft) :
      Tendsto (fun n=>y n z) atTop (𝓝 (Q (g z))) := by
    have hLimAt : Tendsto (fun n=>nativeHoferEvenOddExtension (v (σ n)) z) atTop (𝓝 (g z)) :=
      hLim.one_value_limit.tendsto_at (hClosed hz.1)
    exact ((Q.continuousAt (hIn z hz.1)).tendsto.comp hLimAt).congr (fun n=>(hLift z hz n).2.2)
  refine ⟨hLift,hConv,?_⟩
  have hTrClosed : IsClosed (({height}:Set ℝ) ×ˢ (ι '' K)) :=
    isClosed_singleton.prod (hK.image_of_continuousOn (hι.continuousOn.mono hKV)).isClosed
  intro z hz hzero
  have hEach (n : ℕ) : y n z∈({height}:Set ℝ)×ˢ(ι '' K) := by
    let m := σ n
    let T := nativeCayleyDiskChart r (ρ m) (nativeCayleyRadialDir (b m))
    obtain ⟨_,hA,hU,hK'⟩ := actual_native_cayley_boundary_trace hr (hρ m) (nativeCayleyRadialDir (b m))
      (native_cayley_radial_dir_unit (b m)) (F.projection m) ι (F.filling m) (F.height m)
      (F.boundaryHeight m) (F.boundaryHeight m-height) K (F.filling_image m)
      (F.disk_constant_height m) (F.boundary_filling m) z hzero
    exact ⟨show F.height m (T z)-(F.boundaryHeight m-height)=height from hA.trans (by ring),
      ⟨F.filling m (T z),hK',hU.symm⟩⟩
  exact hTrClosed.mem_of_tendsto (hConv z ⟨hz,hzero.le⟩) (Eventually.of_forall hEach)

#print axioms actual_native_bishop_same_Cayley_C1_limit_has_native_seam_trace
end CannasHarness.Smooth.Ch11HoferNativeBoundary
