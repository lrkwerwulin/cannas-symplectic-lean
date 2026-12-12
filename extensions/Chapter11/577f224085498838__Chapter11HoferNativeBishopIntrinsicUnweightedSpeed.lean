import CannasHarness.Chapter11HoferNativeBishopUnweightedFeedsTwoWindows

/-! An actual intrinsic speed can be maximized without a single chart
on the whole disk. Transport into a local common chart is not automatic:
the speed must control the actual coordinate derivative on the points
at which the Cayley windows sample the original maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Metric Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
local notation "TB" => TangentBundle IE M
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_unweighted_intrinsic_affine_speed
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (speed : TB→ℝ) (hC : Continuous speed)
    (hHom : ∀ (p : M) (c : ℝ) (v : E),0≤c→speed (⟨p,c • v⟩ : TB)=c*speed (⟨p,v⟩ : TB))
    (x : ℕ→P) (hx : ∀ n,x n∈nativeHoferRoundClosedDisk r)
    (hBlow : Tendsto (fun n=>nativeBubbleGradientSize speed (F.projection n) (F.height n) (x n)) atTop atTop) :
    let g := fun n=>nativeBubbleGradientSize speed (F.projection n) (F.height n)
    ∃ S : NativeHoferUnweightedDiskSelection r g,
      (∀ n (shift : ℝ),
        nativeBubbleGradientSize speed (nativeBubbleProjection (F.projection (n+S.tail)) (S.center n) (S.scale n))
          (nativeBubbleHeight (F.height (n+S.tail)) (S.center n) (S.scale n) shift) 0=1) ∧
      ∀ n (shift : ℝ) z,nativeBubbleAffine (S.center n) (S.scale n) z∈nativeHoferRoundClosedDisk r→
        nativeBubbleGradientSize speed (nativeBubbleProjection (F.projection (n+S.tail)) (S.center n) (S.scale n))
          (nativeBubbleHeight (F.height (n+S.tail)) (S.center n) (S.scale n) shift) z≤2 := by
  let g := fun n=>nativeBubbleGradientSize speed (F.projection n) (F.height n)
  have hG (n : ℕ) : ContinuousOn (g n) (nativeHoferRoundClosedDisk r) :=
    (native_bubble_gradient_size_continuousOn (F.isOpen_neighborhood n)
      speed hC (F.projection n) (F.height n) (F.projection_smooth n) (F.height_smooth n)).mono (F.roundClosed_subset n)
  obtain ⟨S⟩ := native_hofer_unweighted_closed_disk_family_selection hr g hG x hx hBlow
  have hScale (n : ℕ) (shift : ℝ) (z : P)
      (hz : nativeBubbleAffine (S.center n) (S.scale n) z∈nativeHoferRoundClosedDisk r) :
      nativeBubbleGradientSize speed (nativeBubbleProjection (F.projection (n+S.tail)) (S.center n) (S.scale n))
          (nativeBubbleHeight (F.height (n+S.tail)) (S.center n) (S.scale n) shift) z =
        S.scale n*g (n+S.tail) (nativeBubbleAffine (S.center n) (S.scale n) z) :=
    native_bubble_actual_gradient_size_scales speed hHom (F.projection (n+S.tail)) (F.height (n+S.tail))
      (F.isOpen_neighborhood (n+S.tail)) (F.projection_smooth (n+S.tail)) (F.height_smooth (n+S.tail))
      (S.center n) (S.scale_pos n) shift z (F.roundClosed_subset (n+S.tail) hz)
  refine ⟨S,?_,fun n shift z hz=>(hScale n shift z hz).trans_le (S.full_closed_disk_cap n _ hz)⟩
  intro n shift
  have h₀ : nativeBubbleAffine (S.center n) (S.scale n) (0:P)=S.center n := by simp [nativeBubbleAffine]
  exact (hScale n shift 0 (h₀.symm ▸ native_hofer_round_disk_subset_closed r (S.center_inside n))).trans
    (h₀.symm ▸ S.center_normalized n)

theorem actual_native_bishop_intrinsic_speed_cap_at_sampled_chart
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (speed : TB→ℝ) (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize speed (F.projection n) (F.height n)))
    (height : ℝ) (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (A : NNReal) (n : ℕ) (z : P) (hz : z.1≤0)
    (hConditions : let T := nativeCayleyDiskChart r (S.scale n) (nativeCayleyRadialDir (S.center n))
      let y := (F.height (n+S.tail) (T z)-(F.boundaryHeight (n+S.tail)-height),F.projection (n+S.tail) (T z))
      y∈Q.target ∧ ‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm (n+S.tail)) (T z)‖≤
        (A:ℝ)*nativeBubbleGradientSize speed (F.projection (n+S.tail)) (F.height (n+S.tail)) (T z)) :
    let T := nativeCayleyDiskChart r (S.scale n) (nativeCayleyRadialDir (S.center n))
    let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm (n+S.tail)
    S.scale n*‖fderiv ℝ w (T z)‖≤2*(A:ℝ) ∧ ‖fderiv ℝ (w∘T) z‖≤4*(A:ℝ) := by
  let T := nativeCayleyDiskChart r (S.scale n) (nativeCayleyRadialDir (S.center n))
  let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm (n+S.tail)
  let g := nativeBubbleGradientSize speed (F.projection (n+S.tail)) (F.height (n+S.tail))
  have hZ : T z∈nativeHoferRoundClosedDisk r :=
    actual_native_bishop_Cayley_closed_left_maps_true_disk hr (S.scale n) (S.scale_pos n) (S.center n) hz
  have hOriginal : S.scale n*‖fderiv ℝ w (T z)‖≤2*(A:ℝ) := by
    calc
      S.scale n*‖fderiv ℝ w (T z)‖≤S.scale n*((A:ℝ)*g (T z)) :=
        mul_le_mul_of_nonneg_left hConditions.2 (S.scale_pos n).le
      _=(S.scale n*g (T z))*(A:ℝ) := by ring
      _≤2*(A:ℝ) := mul_le_mul_of_nonneg_right (S.full_closed_disk_cap n _ hZ) A.2
  have hw : DifferentiableAt ℝ w (T z) :=
    (actual_native_bishop_before_Cayley_contDiffAt_of_chart_target F height Q hQ (n+S.tail)
      (T z) hZ hConditions.1).differentiableAt (by simp)
  have h₂ : S.scale n*‖fderiv ℝ w (T z)‖≤((2*A:NNReal):ℝ) := by
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat] using hOriginal
  have h := (actual_native_hofer_Cayley_pullback_true_gradient_cap hr (S.scale_pos n)
    (nativeCayleyRadialDir (S.center n)) (native_cayley_radial_dir_unit (S.center n))
    w z hz (2*A) hw h₂).2
  refine ⟨hOriginal,h.trans_eq ?_⟩
  push_cast
  ring

#print axioms actual_native_bishop_unweighted_intrinsic_affine_speed
#print axioms actual_native_bishop_intrinsic_speed_cap_at_sampled_chart
end CannasHarness.Smooth.Ch11HoferNativeBubble
