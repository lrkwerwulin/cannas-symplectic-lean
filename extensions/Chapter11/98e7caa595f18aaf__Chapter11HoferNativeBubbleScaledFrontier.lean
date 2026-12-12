import CannasHarness.Chapter11HoferNativeWeightedGradientRescaling

/-! Exact scaled distance to the true transformed round boundary.
If the boundary stays at bounded scaled distance along arbitrarily
late terms, whole-plane exhaustion on those terms is impossible. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel

theorem native_bubble_scaled_ambient_dist (b : P) {ρ : ℝ} (hρ : 0<ρ) (z : P) :
    dist b (nativeBubbleAffine b ρ z)=ρ*dist (0:P) z := by
  rw [dist_comm b,dist_eq_norm,dist_zero_left,nativeBubbleAffine,
    add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]

theorem native_bubble_round_rescaled_frontier_nonempty {r : ℝ} (hr : 0<r)
    (b : P) {ρ : ℝ} (hρ : 0<ρ) :
    (frontier (nativeBubbleAffine b ρ ⁻¹' nativeHoferRoundDisk r)).Nonempty := by
  rw [native_bubble_round_rescaled_frontier hr b hρ]
  obtain ⟨w,hw⟩ := native_round_boundary_nonempty r
  obtain ⟨z,hz⟩ := native_bubble_affine_surjective b hρ.ne' w
  exact ⟨z,show nativeBubbleAffine b ρ z∈nativeRoundBoundary r from hz.symm ▸ hw⟩

theorem native_bubble_round_rescaled_frontier_dist {r : ℝ} (hr : 0<r)
    (b : P) {ρ : ℝ} (hρ : 0<ρ) :
    infDist (0:P) (frontier (nativeBubbleAffine b ρ ⁻¹' nativeHoferRoundDisk r))=
      nativeRoundBoundaryDist r b/ρ := by
  let T := nativeBubbleAffine b ρ
  let C := nativeRoundBoundary r
  let C' := T ⁻¹' C
  have hC : C.Nonempty := native_round_boundary_nonempty r
  have hC' : C'.Nonempty := by
    obtain ⟨w,hw⟩ := hC
    obtain ⟨z,hz⟩ := native_bubble_affine_surjective b hρ.ne' w
    refine ⟨z,?_⟩
    change nativeBubbleAffine b ρ z∈C
    rwa [hz]
  rw [native_bubble_round_rescaled_frontier hr b hρ]
  change infDist (0:P) C'=infDist b C/ρ
  apply le_antisymm
  · apply (le_div_iff₀ hρ).mpr
    apply (le_infDist hC).mpr
    intro w hw
    obtain ⟨z,rfl⟩ := native_bubble_affine_surjective b hρ.ne' w
    rw [native_bubble_scaled_ambient_dist b hρ z,mul_comm (infDist (0:P) C') ρ]
    exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (show z∈C' from hw)) hρ.le
  · apply (le_infDist hC').mpr
    intro z hz
    apply (div_le_iff₀ hρ).mpr
    rw [mul_comm (dist (0:P) z) ρ,← native_bubble_scaled_ambient_dist b hρ z]
    exact infDist_le_dist_of_mem (show T z∈C from hz)

theorem native_bubble_no_whole_plane_exhaustion_of_frequently_near_boundary
    {r : ℝ} (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (L : ℝ)
    (hNear : ∃ᶠ n : ℕ in atTop,nativeRoundBoundaryDist r (b n)/ρ n≤L) :
    ¬(∀ B : ℝ,∀ᶠ n : ℕ in atTop,
      closedBall (0:P) B⊆nativeBubbleAffine (b n) (ρ n) ⁻¹' nativeHoferRoundDisk r) := by
  intro hEx
  obtain ⟨n,hL,hB⟩ := (hNear.and_eventually (hEx (L+1))).exists
  let U := nativeBubbleAffine (b n) (ρ n) ⁻¹' nativeHoferRoundDisk r
  have hn : (frontier U).Nonempty := native_bubble_round_rescaled_frontier_nonempty hr (b n) (hρ n)
  have hD : infDist (0:P) (frontier U)<L+1 :=
    (native_bubble_round_rescaled_frontier_dist hr (b n) (hρ n)).trans_lt
      (hL.trans_lt (by linarith))
  obtain ⟨z,hz,hzD⟩ := (infDist_lt_iff hn).mp hD
  have hzU : z∈U := hB (mem_closedBall'.mpr hzD.le)
  have hzNot : z∉U := by
    change z∈frontier (nativeBubbleAffine (b n) (ρ n) ⁻¹' nativeHoferRoundDisk r) at hz
    rw [native_bubble_round_rescaled_frontier hr (b n) (hρ n)] at hz
    exact native_round_boundary_subset_compl r hz
  exact hzNot hzU

#print axioms native_bubble_round_rescaled_frontier_dist
#print axioms native_bubble_no_whole_plane_exhaustion_of_frequently_near_boundary
end CannasHarness.Smooth.Ch11HoferNativeBubble
