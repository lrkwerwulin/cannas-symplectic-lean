import CannasHarness.Chapter11HoferNativeBishopIntrinsicUnweightedSpeed

/-! Literal original-coordinate gradient, true affine origin and
Cayley closed sides, plus the genuine normalized boundary alternative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Metric Function Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
open Ch11HoferNativeBubble Ch11HoferNativeBoundary
namespace ActualHoferNativeBishopUnweightedClosedDiskRaw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_original_chart_Bishop_unweighted_normalization_and_real_boundary_branch
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M)) (hQ : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (hFull : ∀ n z,z∈nativeHoferRoundClosedDisk r→
      (F.height n z-(F.boundaryHeight n-height),F.projection n z)∈Q.target)
    (x : ℕ→P) (hx : ∀ n,x n∈nativeHoferRoundClosedDisk r)
    (hBlow : Tendsto (fun n=>‖fderiv ℝ
      (fun z=>Q.symm (F.height n z-(F.boundaryHeight n-height),F.projection n z)) (x n)‖) atTop atTop) :
    let w := fun n z=>Q.symm (F.height n z-(F.boundaryHeight n-height),F.projection n z)
    ∃ S : NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ (w n) z‖),
      (∀ n,‖fderiv ℝ (fun z=>w (n+S.tail) (S.center n+S.scale n • z)) (0:P)‖=1) ∧
      (∀ n z,z.1≤0→
        let T := nativeCayleyDiskChart r (S.scale n) (nativeCayleyRadialDir (S.center n))
        S.scale n*‖fderiv ℝ (w (n+S.tail)) (T z)‖≤2 ∧
        ‖fderiv ℝ (w (n+S.tail)∘T) z‖≤4) ∧
      (∀ n,S.maximum n∈nativeRoundBoundary r→nativeRoundBoundaryDist r (S.center n)/S.scale n≤1) ∧
      ((∀ B : ℝ,∀ᶠ n : ℕ in atTop,closedBall (0:P) B⊆
        (fun z=>S.center n+S.scale n • z) ⁻¹' nativeHoferRoundDisk r) ∨
       (∃ (B : ℝ) (τ : ℕ→ℕ),StrictMono (fun n=>τ n+S.tail) ∧
        ∀ n,nativeRoundBoundaryDist r (S.center (τ n))/S.scale (τ n)≤B)) := by
  obtain ⟨S,hCenter,_hScaled,hCayley⟩ :=
    actual_native_bishop_full_chart_unweighted_gradient_selection F hr height Q hQ hFull x hx hBlow
  refine ⟨S,hCenter,fun n z hz=>hCayley id n z hz,fun n hz=>S.scaled_boundary_distance_le_one_of_max_on_circle n hz,?_⟩
  rcases S.actual_interior_or_frequently_near_boundary hr with h|⟨B,hB,_⟩
  · exact Or.inl h.2
  · obtain ⟨τ,p,d,_hτ,hτ',_hp,hNear,_hChart,_hCap⟩ :=
      S.actual_Cayley_boundary_subsequence_keeps_original_speed_cap hr B hB
    exact Or.inr ⟨B,τ,hτ',hNear⟩

#print axioms actual_original_chart_Bishop_unweighted_normalization_and_real_boundary_branch
end ActualHoferNativeBishopUnweightedClosedDiskRaw
