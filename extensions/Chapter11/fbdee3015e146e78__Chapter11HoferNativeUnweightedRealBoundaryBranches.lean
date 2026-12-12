import CannasHarness.Chapter11HoferNativeUnweightedClosedDiskSelection

/-! The exact selected center is interior, but its scaled distance may
stay bounded. Its genuine affine full-plane exhaustion and bounded
boundary branch are different events. The existing actual Cayley chart
selection is applied to these very centers, with the same full closed
disk speed bound along the selected original indices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

namespace NativeHoferUnweightedDiskSelection

def scaledDistance {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (n : ℕ) : ℝ :=
  nativeRoundBoundaryDist r (S.center n)/S.scale n

theorem scaled_boundary_distance_le_one_of_max_on_circle
    {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g)
    (n : ℕ) (h : S.maximum n∈nativeRoundBoundary r) : S.scaledDistance n≤1 := by
  have hD := (S.scaled_center_distance_comparison n).1
  simpa only [scaledDistance,show nativeRoundBoundaryDist r (S.maximum n)=0 from infDist_zero_of_mem h,
    zero_mul,zero_add] using hD

theorem covers_every_actual_affine_ball_of_scaled_distance_infinite
    {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g)
    (h : Tendsto S.scaledDistance atTop atTop) :
    ∀ B : ℝ,∀ᶠ n : ℕ in atTop,
      closedBall (0:P) B⊆nativeBubbleAffine (S.center n) (S.scale n) ⁻¹' nativeHoferRoundDisk r := by
  let d := fun n=>nativeRoundBoundaryDist r (S.center n)
  have hBall (n : ℕ) : ball (S.center n) (d n)⊆nativeHoferRoundDisk r := by
    rw [show d n=infDist (S.center n) (nativeHoferRoundDisk r)ᶜ from native_round_boundary_dist_eq_compl
      (native_hofer_round_disk_subset_closed r (S.center_inside n))]
    exact ball_infDist_compl_subset
  exact native_affine_bubble_contains_every_closed_ball (fun _=>nativeHoferRoundDisk r)
    S.center S.scale d S.scale_pos hBall h

theorem actual_interior_or_frequently_near_boundary
    {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (hr : 0<r) :
    (Tendsto S.scaledDistance atTop atTop ∧
      ∀ B : ℝ,∀ᶠ n : ℕ in atTop,
        closedBall (0:P) B⊆nativeBubbleAffine (S.center n) (S.scale n) ⁻¹' nativeHoferRoundDisk r) ∨
    (∃ B : ℝ,(∃ᶠ n : ℕ in atTop,S.scaledDistance n≤B) ∧
      ¬(∀ L : ℝ,∀ᶠ n : ℕ in atTop,
        closedBall (0:P) L⊆nativeBubbleAffine (S.center n) (S.scale n) ⁻¹' nativeHoferRoundDisk r)) := by
  by_cases h : Tendsto S.scaledDistance atTop atTop
  · exact Or.inl ⟨h,S.covers_every_actual_affine_ball_of_scaled_distance_infinite h⟩
  · rw [Filter.tendsto_atTop] at h
    push Not at h
    obtain ⟨B,hB⟩ := h
    have hNear : ∃ᶠ n : ℕ in atTop,S.scaledDistance n≤B := hB.mono (fun _ h=>h.le)
    exact Or.inr ⟨B,hNear,native_bubble_no_whole_plane_exhaustion_of_frequently_near_boundary hr
      S.center S.scale S.scale_pos B hNear⟩

theorem actual_Cayley_boundary_subsequence_keeps_original_speed_cap
    {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (hr : 0<r)
    (B : ℝ) (hNear : ∃ᶠ n : ℕ in atTop,S.scaledDistance n≤B) :
    ∃ (τ : ℕ→ℕ) (p : P) (d : ℝ),
      let q := fun n=>nativeCayleyRadialDir (S.center (τ n))
      let c := fun n=>nativeCayleyScale r (S.scale (τ n))
      let h := fun n=>(r-‖Complex.equivRealProdCLM.symm (S.center (τ n))‖)/S.scale (τ n)
      let T := fun n=>nativeCayleyDiskChart r (S.scale (τ n)) (q n)
      let A := fun n=>nativeCayleyDiskRescaled (q n) (h n) (c n)
      let D := fun n z=>nativeCayleyProdMultiplier (nativeCayleyRescaledDeriv (q n) (c n)
        (Complex.equivRealProdCLM.symm z))
      let q₀ := Complex.equivRealProdCLM.symm p/(r:ℂ)
      StrictMono τ ∧ StrictMono (fun n=>τ n+S.tail) ∧ p∈nativeRoundBoundary r ∧
      (∀ n,S.scaledDistance (τ n)≤B) ∧
      (∀ W : Set P,IsCompact W→(∀ z∈W,z.1≤0)→
        TendstoUniformlyOn (fun n z=>(A n z,D n z))
          (fun z=>(nativeCayleyDiskRescaled q₀ (d/r) 0 z,nativeCayleyProdMultiplier q₀)) atTop W) ∧
      (∀ n z,z.1≤0→T n z∈nativeHoferRoundClosedDisk r ∧
        S.scale (τ n)*g (τ n+S.tail) (T n z)≤2) := by
  obtain ⟨τ,p,d,hτ,hNear',hp,_hd,_hb,_hOff,_hBij,hLim,_hNormal⟩ :=
    actual_native_near_boundary_cayley_coordinate_subsequence hr S.center S.scale S.scale_pos
      S.scale_zero S.center_inside B hNear
  refine ⟨τ,p,d,hτ,fun _ _ hi=>Nat.add_lt_add_right (hτ hi) _,hp,hNear',hLim,?_⟩
  intro n z hz
  have hX := actual_native_bishop_Cayley_closed_left_maps_true_disk hr
    (S.scale (τ n)) (S.scale_pos (τ n)) (S.center (τ n)) hz
  exact ⟨hX,S.full_closed_disk_cap (τ n) _ hX⟩

end NativeHoferUnweightedDiskSelection

#print axioms NativeHoferUnweightedDiskSelection.scaled_boundary_distance_le_one_of_max_on_circle
#print axioms NativeHoferUnweightedDiskSelection.covers_every_actual_affine_ball_of_scaled_distance_infinite
#print axioms NativeHoferUnweightedDiskSelection.actual_interior_or_frequently_near_boundary
#print axioms NativeHoferUnweightedDiskSelection.actual_Cayley_boundary_subsequence_keeps_original_speed_cap
end CannasHarness.Smooth.Ch11HoferNativeBubble
