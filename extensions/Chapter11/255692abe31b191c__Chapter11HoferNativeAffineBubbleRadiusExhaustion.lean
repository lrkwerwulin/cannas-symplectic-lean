import CannasHarness.Chapter11HoferNativeAffineBubbleCoordinates

/-! True affine reparametrized disks exhaust the whole Cartesian
source when the available radius divided by the blow-up scale
diverges. Even every fixed closed ball is eventually inside. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel

theorem native_affine_bubble_contains_every_closed_ball
    (U : ℕ→Set P) (b : ℕ→P) (r δ : ℕ→ℝ)
    (hr : ∀ n,0<r n) (hBall : ∀ n,ball (b n) (δ n)⊆U n)
    (hRatio : Tendsto (fun n=>δ n/r n) atTop atTop)
    (L : ℝ) :
    ∀ᶠ n : ℕ in atTop,closedBall (0:P) L⊆nativeBubbleAffine (b n) (r n) ⁻¹' U n := by
  have hE : ∀ᶠ n : ℕ in atTop,L<δ n/r n := hRatio.eventually (eventually_gt_atTop L)
  refine hE.mono (fun n hn z hz=>?_ )
  apply hBall n
  change dist (nativeBubbleAffine (b n) (r n) z) (b n)<δ n
  rw [dist_eq_norm,nativeBubbleAffine,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hr n),mul_comm]
  have hz' : ‖z‖≤L := mem_closedBall_zero_iff.mp hz
  exact (lt_div_iff₀ (hr n)).mp (hz'.trans_lt hn)

theorem native_affine_bubble_pointwise_exhaustion
    (U : ℕ→Set P) (b : ℕ→P) (r δ : ℕ→ℝ)
    (hr : ∀ n,0<r n) (hBall : ∀ n,ball (b n) (δ n)⊆U n)
    (hRatio : Tendsto (fun n=>δ n/r n) atTop atTop)
    (z : P) : ∀ᶠ n : ℕ in atTop,nativeBubbleAffine (b n) (r n) z∈U n :=
  (native_affine_bubble_contains_every_closed_ball U b r δ hr hBall hRatio ‖z‖).mono
    (fun _ h=>h (mem_closedBall_zero_iff.mpr le_rfl))

#print axioms native_affine_bubble_contains_every_closed_ball
#print axioms native_affine_bubble_pointwise_exhaustion
end CannasHarness.Smooth.Ch11HoferNativeBubble
