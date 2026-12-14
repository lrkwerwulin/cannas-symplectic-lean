import CannasHarness.Chapter11HoferNativeBishopSelectedZeroDepthJetAtOrigin

/-! Infinite scaled depth selects the actual original affine
whole-plane exhaustion on precisely the given indices; it is not
a seam window. An abstract scalar selection illustrates that a
circle maximum is an extra geometric hypothesis, not automatic. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option synthInstance.maxHeartbeats 970000
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel

theorem NativeHoferUnweightedDiskSelection.actual_same_radial_depth_escape_affine_whole_plane
    {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (hr : 0<r)
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (hFar : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop atTop) :
    StrictMono (fun n=>σ n+S.tail) ∧
      (∀ R : ℝ,∀ᶠ n in atTop,closedBall (0:P) R⊆
        nativeBubbleAffine (S.center (σ n)) (S.scale (σ n)) ⁻¹' nativeHoferRoundDisk r) ∧
      ∀ p : P,∀ R : ℝ,∀ᶠ n in atTop,
        nativeCayleyOriginalCenterPoint r (S.scale (σ n)) (S.center (σ n))∉closedBall p R := by
  let b := S.center∘σ
  let ρ := S.scale∘σ
  let d := fun n=>nativeRoundBoundaryDist r (b n)
  have h₂ (n : ℕ) : nativeCayleyCenterDepth r (ρ n) (b n)≤2*(d n/ρ n) :=
    (actual_native_Cayley_selected_center_factor_and_depth_exact
      hr (S.scale_pos (σ n)) (b n) (S.center_inside (σ n))).2.2.2.2.2.2.1
  have hd : Tendsto (fun n=>d n/ρ n) atTop atTop := by
    apply tendsto_atTop_mono _ (hFar.atTop_div_const (show (0:ℝ)<2 by norm_num))
    intro n
    apply (div_le_iff₀ (show (0:ℝ)<2 by norm_num)).mpr
    change nativeCayleyCenterDepth r (ρ n) (b n)≤(d n/ρ n)*2
    rw [mul_comm]
    exact h₂ n
  have hBall (n : ℕ) : ball (b n) (d n)⊆nativeHoferRoundDisk r := by
    rw [show d n=infDist (b n) (nativeHoferRoundDisk r)ᶜ from native_round_boundary_dist_eq_compl
      (native_hofer_round_disk_subset_closed r (S.center_inside (σ n)))]
    exact ball_infDist_compl_subset
  have hZ := (actual_native_Cayley_selected_center_escape_iff_true_scaled_dist hr b ρ
    (fun n=>S.scale_pos (σ n)) (fun n=>S.center_inside (σ n))).mpr hd
  exact ⟨fun _ _ h=>Nat.add_lt_add_right (hσ h) _,
    native_affine_bubble_contains_every_closed_ball (fun _=>nativeHoferRoundDisk r) b ρ d
      (fun n=>S.scale_pos (σ n)) hBall hd,
    native_hofer_actual_Cayley_escaping_centers_leave_all_fixed_windows _ hZ⟩

theorem NativeHoferUnweightedDiskSelection.actual_radial_depth_bounded_if_max_on_original_circle
    {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (hr : 0<r)
    (n : ℕ) (hMax : S.maximum n∈nativeRoundBoundary r) :
    nativeCayleyCenterDepth r (S.scale n) (S.center n)≤2 := by
  have hd : nativeRoundBoundaryDist r (S.center n)/S.scale n≤1 :=
    S.scaled_boundary_distance_le_one_of_max_on_circle n hMax
  have he := (actual_native_Cayley_selected_center_factor_and_depth_exact hr (S.scale_pos n)
    (S.center n) (S.center_inside n)).2.2.2.2.2.2.1
  linarith

/-- A scalar normalization record by itself does not force any
bounded scaled depth. This is not a Bishop-family example. -/
theorem native_hofer_abstract_closed_disk_selection_can_have_unbounded_radial_depth :
    ∃ S : NativeHoferUnweightedDiskSelection (1:ℝ) (fun n _=>(n:ℝ)+1),
      Tendsto (fun n=>nativeCayleyCenterDepth 1 (S.scale n) (S.center n)) atTop atTop := by
  let g : ℕ→P→ℝ := fun n _=>(n:ℝ)+1
  let ρ : ℕ→ℝ := fun n=>((n:ℝ)+1)⁻¹
  have hp (n : ℕ) : 0<(n:ℝ)+1 := by positivity
  have hInf : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _=>le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hDisk : (0:P)∈nativeHoferRoundDisk 1 := by
    norm_num [nativeHoferRoundDisk,nativeHoferRadiusSq]
  have hClosed : (0:P)∈nativeHoferRoundClosedDisk 1 :=
    native_hofer_round_disk_subset_closed 1 hDisk
  let S : NativeHoferUnweightedDiskSelection 1 g := {
    tail:=0, maximum:=fun _=>0, center:=fun _=>0,scale:=ρ,
    maximum_mem:=fun _=>hClosed,center_inside:=fun _=>hDisk,
    exact_max:=fun n x _=>by
      change g (n+0) x≤g (n+0) 0
      exact le_rfl
    max_pos:=fun n=>by simpa [g] using hp n,
    retained_half:=fun n=>by simpa [g] using half_lt_self (hp n),
    close_to_max:=fun n=>by simpa [g] using inv_pos.mpr (hp n),
    scale_def:=fun _=>by simp [ρ,g],
    scale_pos:=fun n=>inv_pos.mpr (hp n),scale_zero:=tendsto_inv_atTop_zero.comp hInf,
    center_normalized:=fun n=>by
      simp [ρ,g,inv_mul_cancel₀ (hp n).ne'],
    full_closed_disk_cap:=fun n _ _=>by
      simp [ρ,g,inv_mul_cancel₀ (hp n).ne'] }
  refine ⟨S,?_⟩
  apply hInf.congr
  intro n
  change (n:ℝ)+1=(1-‖Complex.equivRealProdCLM.symm (0:P)‖)/((n:ℝ)+1)⁻¹
  simp

#print axioms NativeHoferUnweightedDiskSelection.actual_same_radial_depth_escape_affine_whole_plane
#print axioms NativeHoferUnweightedDiskSelection.actual_radial_depth_bounded_if_max_on_original_circle
#print axioms native_hofer_abstract_closed_disk_selection_can_have_unbounded_radial_depth
end CannasHarness.Smooth.Ch11HoferNativeBubble
