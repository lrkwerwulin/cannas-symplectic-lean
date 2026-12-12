import CannasHarness.Chapter11HoferNativeBishopCayleyActualNonconstantLimit

/-! Literal normal-axis moving point, both fixed seam windows, actual
same-index original Bishop maps, true nonzero derivative and different
native points in the identical target chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
open Ch11HoferNativeBubble Ch11HoferNativeBoundary
namespace ActualHoferNativeBishopCayleyNonconstantRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_same_Bishop_Cayley_subsequence_in_two_windows_nonconstant
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (height : ℝ) (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (S : NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ
      (fun w=>Q.symm (F.height n w-(F.boundaryHeight n-height),F.projection n w)) z‖))
    (τ : ℕ→ℕ) (hτ : StrictMono τ) (a : P) (ha : a∈nativeRoundBoundary r) (d : ℝ)
    (hb : Tendsto (fun n=>S.center (τ n)) atTop (𝓝 a))
    (hOff : Tendsto (fun n=>nativeRoundBoundaryOffset r (S.scale (τ n)) (S.center (τ n))) atTop (𝓝 d))
    (p q : P) (hp : p.1=0) (hq : q.1=0) (ε₁ ε₂ : ℝ) (K' : Set W) (hK : K'⊆Q.source)
    (hFit₁ : max |d/r| |p.2|<ε₁) (hFit₂ : max |d/r| |q.2|<ε₂)
    (hImg : ∀ n y,y∈ball p ε₁∪ball q ε₂→y.1≤0→
      let k := τ n+S.tail
      let T := nativeCayleyDiskChart r (S.scale (τ n)) (nativeCayleyRadialDir (S.center (τ n)))
      (F.height k (T y)-(F.boundaryHeight k-height),F.projection k (T y))∈Q.target)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hC : let f := fun n=>nativeHoferEvenOddExtension (fun y=>
      let k := τ n+S.tail
      let T := nativeCayleyDiskChart r (S.scale (τ n)) (nativeCayleyRadialDir (S.center (τ n)))
      Q.symm (F.height k (T y)-(F.boundaryHeight k-height),F.projection k (T y)))
      NativeHoferCRTwoWindowC1Limit p q ε₁ ε₂ K' 4 f σ g D) :
    let x : P := (-(d/r),0)
    let z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (τ (σ n))) (S.center (τ (σ n)))
    StrictMono (fun n=>τ (σ n)+S.tail) ∧
    (∀ᶠ n in atTop,z n∈ball p ε₁∩ball q ε₂) ∧
    (∀ n,nativeCayleyDiskChart r (S.scale (τ (σ n))) (nativeCayleyRadialDir (S.center (τ (σ n)))) (z n)=S.center (τ (σ n))) ∧
    (1/8:ℝ)≤‖fderiv ℝ g x‖ ∧
    ∀ δ>0,∃ y∈(ball p ε₁∪ball q ε₂)∩ball x δ,y.1<0 ∧ Q (g y)≠Q (g x) := by
  let x : P := (-(d/r),0)
  let z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (τ n)) (S.center (τ n))
  have hZ : Tendsto z atTop (𝓝 x) :=
    actual_native_Cayley_inverse_center_limit hr (fun n=>S.scale_pos (τ n))
      (S.scale_zero.comp hτ.tendsto_atTop) hb ha hOff
  have hx : x∈ball p ε₁∪ball q ε₂ :=
    Or.inl ((native_Cayley_inverse_center_limit_mem_fixed_seam_window r d ε₁ p hp).mpr hFit₁)
  have hBoth := native_Cayley_center_eventually_in_both_fixed_seam_windows r d ε₁ ε₂ p q hp hq hFit₁ hFit₂ z hZ
  obtain ⟨hσ,_,_,hD,hN⟩ := actual_native_bishop_Cayley_same_chart_sequence_nonconstant_left_limit
    F hr height Q hQ S τ hτ x hZ p q ε₁ ε₂ K' hK hx (fun n y hy=>hImg n y hy.1 hy.2) σ g D hC
  refine ⟨hσ,hC.first.strict_subsequence.tendsto_atTop.eventually hBoth,?_,hD,?_⟩
  · intro n
    exact (actual_native_Cayley_original_center_inverse hr (S.scale_pos (τ (σ n))) (S.center (τ (σ n)))
      (S.center_inside (τ (σ n)))).2.2.1
  · intro δ hδ
    obtain ⟨y,hy,_,hNot⟩ := hN δ hδ
    exact ⟨y,hy.1,hy.2,hNot⟩

#print axioms actual_same_Bishop_Cayley_subsequence_in_two_windows_nonconstant
end ActualHoferNativeBishopCayleyNonconstantRaw
