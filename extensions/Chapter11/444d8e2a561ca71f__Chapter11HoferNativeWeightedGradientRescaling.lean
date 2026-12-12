import CannasHarness.Chapter11HoferNativeWeightedDiskMaximum
import CannasHarness.Chapter11HoferNativeBubbleActualGradient

/-! Actual weighted point selection on a fixed geometric round disk.
The hypothesis is weighted interior first-derivative divergence, not
merely large derivatives, some of which may occur on the boundary.
The geometric conclusions need no equation. No convergence is inferred. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Filter Function Manifold Bundle Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

/-- Recenter the actual longitudinal height at the selected point. -/
def nativeBubbleCenteredHeight (a : P→ℝ) (b : P) (ρ : ℝ) : P→ℝ :=
  nativeBubbleHeight a b ρ (a b)

theorem native_bubble_centered_height_zero (a : P→ℝ) (b : P) (ρ : ℝ) :
    nativeBubbleCenteredHeight a b ρ 0=0 := by
  simp [nativeBubbleCenteredHeight,nativeBubbleHeight,nativeBubbleAffine]

theorem native_bubble_round_rescaled_frontier {r : ℝ} (hr : 0<r)
    (b : P) {ρ : ℝ} (hρ : 0<ρ) :
    frontier (nativeBubbleAffine b ρ ⁻¹' nativeHoferRoundDisk r)=
      nativeBubbleAffine b ρ ⁻¹' nativeRoundBoundary r := by
  let H : P≃ₜP := (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft b)
  change frontier (H ⁻¹' nativeHoferRoundDisk r)=H ⁻¹' nativeRoundBoundary r
  rw [← native_round_disk_frontier hr]
  exact (H.preimage_frontier (nativeHoferRoundDisk r)).symm

/-- If the original height is constant on the true original boundary,
the new height is constant on the true new boundary, with exactly
the center translation. No new zero boundary value is asserted. -/
theorem native_bubble_round_rescaled_boundary_height {r : ℝ} (hr : 0<r)
    (a : P→ℝ) (b : P) {ρ : ℝ} (hρ : 0<ρ) (c : ℝ)
    (hc : ∀ z∈nativeRoundBoundary r,a z=c) :
    ∀ z∈frontier (nativeBubbleAffine b ρ ⁻¹' nativeHoferRoundDisk r),
      nativeBubbleCenteredHeight a b ρ z=c-a b := by
  intro z hz
  rw [native_bubble_round_rescaled_frontier hr b hρ] at hz
  exact congrArg (fun t : ℝ=>t-a b) (hc _ hz)

/-- A genuine compact-disk maximizer and actual differentiated maps.
A finite prefix is removed so that normalization is valid at every
reindexed term. Every fixed closed ball eventually lies in the
controlled rescaled region, not just in the domain. -/
theorem actual_native_fixed_round_disk_weighted_gradient_rescaling {r : ℝ} (hr : 0<r)
    (W : ℕ→Set P) (hW : ∀ n,IsOpen (W n))
    (hCover : ∀ n,nativeHoferRoundClosedDisk r⊆W n)
    (u : ℕ→P→M) (a : ℕ→P→ℝ)
    (hu : ∀ n,ContMDiffOn IP IE ∞ (u n) (W n)) (ha : ∀ n,ContDiffOn ℝ ∞ (a n) (W n))
    (speed : TB→ℝ) (hs : Continuous speed) (hs₀ : ∀ w,0≤speed w)
    (hsScale : ∀ (p : M) (c : ℝ) (w : E),0≤c→
      speed (⟨p,c • w⟩ : TB)=c*speed (⟨p,w⟩ : TB))
    (q : ℕ→P) (hq : ∀ n,q n∈nativeHoferRoundDisk r)
    (hWeighted : Tendsto (fun n=>nativeRoundBoundaryDist r (q n)*
      nativeBubbleGradientSize speed (u n) (a n) (q n)) atTop atTop) :
    ∃ N : ℕ, ∃ b : ℕ→P, ∃ ρ δ : ℕ→ℝ,
      (∀ n,b n∈nativeHoferRoundDisk r ∧
        IsMaxOn (fun z=>nativeRoundBoundaryDist r z*nativeBubbleGradientSize speed
          (u (n+N)) (a (n+N)) z) (nativeHoferRoundClosedDisk r) (b n) ∧
        0<ρ n ∧ ρ n=(nativeBubbleGradientSize speed (u (n+N)) (a (n+N)) (b n))⁻¹ ∧
        0<δ n ∧ δ n=nativeRoundBoundaryDist r (b n)/2 ∧
        nativeBubbleCenteredHeight (a (n+N)) (b n) (ρ n) 0=0 ∧
        nativeBubbleGradientSize speed (nativeBubbleProjection (u (n+N)) (b n) (ρ n))
          (nativeBubbleCenteredHeight (a (n+N)) (b n) (ρ n)) 0=1 ∧
        (∀ z∈ball (0:P) (δ n/ρ n),
          nativeBubbleAffine (b n) (ρ n) z∈nativeHoferRoundDisk r ∧
          nativeBubbleGradientSize speed (nativeBubbleProjection (u (n+N)) (b n) (ρ n))
            (nativeBubbleCenteredHeight (a (n+N)) (b n) (ρ n)) z≤2)) ∧
      Tendsto ρ atTop (𝓝 0) ∧ Tendsto (fun n=>δ n/ρ n) atTop atTop ∧
      (∀ L : ℝ,∀ᶠ n : ℕ in atTop,∀ z∈closedBall (0:P) L,
        nativeBubbleAffine (b n) (ρ n) z∈nativeHoferRoundDisk r ∧
        nativeBubbleGradientSize speed (nativeBubbleProjection (u (n+N)) (b n) (ρ n))
          (nativeBubbleCenteredHeight (a (n+N)) (b n) (ρ n)) z≤2) := by
  let g : ℕ→P→ℝ := fun n=>nativeBubbleGradientSize speed (u n) (a n)
  have hG (n : ℕ) : ContinuousOn (g n) (nativeHoferRoundClosedDisk r) :=
    (native_bubble_gradient_size_continuousOn (hW n) speed hs (u n) (a n) (hu n) (ha n)).mono (hCover n)
  have hG0 (n : ℕ) (z : P) : 0≤g n z :=
    native_bubble_gradient_size_nonneg speed hs₀ (u n) (a n) z
  obtain ⟨N,b,ρ,δ,hN,hZero,hRatio,_⟩ :=
    native_weighted_disk_tail_rescaling hr g hG (fun n z _=>hG0 n z) q hq hWeighted
  let U' : ℕ→P→M := fun n=>nativeBubbleProjection (u (n+N)) (b n) (ρ n)
  let A' : ℕ→P→ℝ := fun n=>nativeBubbleCenteredHeight (a (n+N)) (b n) (ρ n)
  have hScale (n : ℕ) (z : P) (hz : nativeBubbleAffine (b n) (ρ n) z∈nativeHoferRoundDisk r) :
      nativeBubbleGradientSize speed (U' n) (A' n) z=
        ρ n*g (n+N) (nativeBubbleAffine (b n) (ρ n) z) :=
    native_bubble_actual_gradient_size_scales speed hsScale (u (n+N)) (a (n+N)) (hW (n+N))
      (hu (n+N)) (ha (n+N)) (b n) (hN n).2.2.1 (a (n+N) (b n)) z
        (hCover (n+N) (native_hofer_round_disk_subset_closed r hz))
  have hLocal (n : ℕ) (z : P) (hz : z∈ball (0:P) (δ n/ρ n)) :
      nativeBubbleAffine (b n) (ρ n) z∈nativeHoferRoundDisk r ∧
        nativeBubbleGradientSize speed (U' n) (A' n) z≤2 := by
    obtain ⟨_,_,hρ,_,_,hBall,_,hB⟩ := hN n
    have hX := (native_affine_bubble_mem_center_ball (b:=b n) hρ (δ n) z).mpr hz
    exact ⟨hBall hX,(hScale n z (hBall hX)).trans_le (hB _ hX)⟩
  refine ⟨N,b,ρ,δ,?_,hZero,hRatio,?_⟩
  · intro n
    obtain ⟨hb,hMax,hρ,hρeq,hδeq,_,hOne,_⟩ := hN n
    have hδ : 0<δ n := hδeq.symm ▸ half_pos (native_round_boundary_dist_pos hb)
    have hT₀ : nativeBubbleAffine (b n) (ρ n) (0:P)=b n := by simp [nativeBubbleAffine]
    have hS := hScale n 0 (hT₀.symm ▸ hb)
    rw [hT₀,hOne] at hS
    exact ⟨hb,hMax,hρ,hρeq,hδ,hδeq,native_bubble_centered_height_zero _ _ _,hS,hLocal n⟩
  · intro L
    exact (hRatio.eventually (eventually_gt_atTop L)).mono
      (fun n hn z hz=>hLocal n z (closedBall_subset_ball hn hz))

#print axioms native_bubble_centered_height_zero
#print axioms native_bubble_round_rescaled_frontier
#print axioms native_bubble_round_rescaled_boundary_height
#print axioms actual_native_fixed_round_disk_weighted_gradient_rescaling
end CannasHarness.Smooth.Ch11HoferNativeBubble
