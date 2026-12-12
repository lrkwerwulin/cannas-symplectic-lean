import CannasHarness.Chapter11HoferNativeUnweightedRealBoundaryBranches
import CannasHarness.Chapter11HoferNativeBishopCayleyTwoFixedC1Windows

/-! In one common genuine target chart on the whole original closed
disk, select by the norm of the actual Fréchet derivative of the
original shifted-lift coordinate maps. This derives the previously
input pre-Cayley gradient bound of two from true blow-up in that chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Metric Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_before_Cayley_contDiffAt_of_chart_target
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IC IW ∞ Q.symm Q.target) (n : ℕ) (z : P)
    (hz : z∈nativeHoferRoundClosedDisk r)
    (hy : (F.height n z-(F.boundaryHeight n-height),F.projection n z)∈Q.target) :
    ContDiffAt ℝ ∞ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n) z := by
  let a := fun w=>F.height n w-(F.boundaryHeight n-height)
  let y := (a z,F.projection n z)
  have hU := F.roundClosed_subset n hz
  have hN := (F.isOpen_neighborhood n).mem_nhds hU
  have hA : ContDiffAt ℝ ∞ a z := ((F.height_smooth n z hU).contDiffAt hN).sub contDiffAt_const
  have hB := (F.projection_smooth n z hU).contMDiffAt hN
  have hLift : ContMDiffAt IP IC ∞ (fun w=>(a w,F.projection n w)) z := hA.contMDiffAt.prodMk hB
  have hi := (hQ y hy).contMDiffAt (Q.open_target.mem_nhds hy)
  exact (hi.comp z hLift).contDiffAt

theorem native_hofer_unweighted_actual_affine_coordinate_gradient_scales
    (w : P→W) (b : P) {ρ : ℝ} (hρ : 0<ρ) (z : P)
    (hD : DifferentiableAt ℝ w (nativeBubbleAffine b ρ z)) :
    ‖fderiv ℝ (w∘nativeBubbleAffine b ρ) z‖=ρ*‖fderiv ℝ w (nativeBubbleAffine b ρ z)‖ := by
  let T := nativeBubbleAffine b ρ
  let A := fderiv ℝ w (T z)
  have h := hD.hasFDerivAt.comp z (native_bubble_affine_hasFDerivAt b ρ z)
  have he : A.comp (nativeBubbleAffineDerivative ρ)=ρ • A := by
    apply ContinuousLinearMap.ext
    intro x
    simp [nativeBubbleAffineDerivative]
  rw [h.fderiv,show (fderiv ℝ w (T z)).comp (nativeBubbleAffineDerivative ρ)=ρ • A from he,
    norm_smul,Real.norm_eq_abs,abs_of_pos hρ]

theorem actual_native_bishop_full_chart_unweighted_gradient_selection
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M)) (hQ : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (hFull : ∀ n z,z∈nativeHoferRoundClosedDisk r→
      (F.height n z-(F.boundaryHeight n-height),F.projection n z)∈Q.target)
    (x : ℕ→P) (hx : ∀ n,x n∈nativeHoferRoundClosedDisk r)
    (hBlow : Tendsto (fun n=>‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n) (x n)‖)
      atTop atTop) :
    let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm
    ∃ S : NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ (w n) z‖),
      (∀ n,‖fderiv ℝ (w (n+S.tail)∘nativeBubbleAffine (S.center n) (S.scale n)) (0:P)‖=1) ∧
      (∀ n z,nativeBubbleAffine (S.center n) (S.scale n) z∈nativeHoferRoundClosedDisk r→
        ‖fderiv ℝ (w (n+S.tail)∘nativeBubbleAffine (S.center n) (S.scale n)) z‖≤2) ∧
      (∀ (τ : ℕ→ℕ) n z,z.1≤0→
        S.scale (τ n)*‖fderiv ℝ (w (τ n+S.tail))
          (nativeCayleyDiskChart r (S.scale (τ n)) (nativeCayleyRadialDir (S.center (τ n))) z)‖≤2 ∧
        ‖fderiv ℝ (w (τ n+S.tail)∘
          nativeCayleyDiskChart r (S.scale (τ n)) (nativeCayleyRadialDir (S.center (τ n)))) z‖≤4) := by
  let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm
  let g := fun n z=>‖fderiv ℝ (w n) z‖
  have hC (n : ℕ) (z : P) (hz : z∈nativeHoferRoundClosedDisk r) : ContDiffAt ℝ ∞ (w n) z :=
    actual_native_bishop_before_Cayley_contDiffAt_of_chart_target F height Q hQ n z hz (hFull n z hz)
  have hCont (n : ℕ) : ContinuousOn (g n) (nativeHoferRoundClosedDisk r) :=
    fun z hz=>(((hC n z hz).continuousAt_fderiv (by simp)).norm).continuousWithinAt
  obtain ⟨S⟩ := native_hofer_unweighted_closed_disk_family_selection hr g hCont x hx hBlow
  have hAffine (n : ℕ) (z : P) (hz : nativeBubbleAffine (S.center n) (S.scale n) z∈nativeHoferRoundClosedDisk r) :
      ‖fderiv ℝ (w (n+S.tail)∘nativeBubbleAffine (S.center n) (S.scale n)) z‖=
        S.scale n*g (n+S.tail) (nativeBubbleAffine (S.center n) (S.scale n) z) :=
    native_hofer_unweighted_actual_affine_coordinate_gradient_scales (w (n+S.tail)) _
      (S.scale_pos n) z ((hC (n+S.tail) _ hz).differentiableAt (by simp))
  refine ⟨S,?_,fun n z hz=>(hAffine n z hz).trans_le (S.full_closed_disk_cap n _ hz),?_⟩
  · intro n
    have h0 : nativeBubbleAffine (S.center n) (S.scale n) (0:P)=S.center n := by simp [nativeBubbleAffine]
    have h := hAffine n 0 (h0.symm ▸ native_hofer_round_disk_subset_closed r (S.center_inside n))
    rw [h0] at h
    exact h.trans (S.center_normalized n)
  · intro τ n z hz
    let j := τ n
    let T := nativeCayleyDiskChart r (S.scale j) (nativeCayleyRadialDir (S.center j))
    have hX : T z∈nativeHoferRoundClosedDisk r :=
      actual_native_bishop_Cayley_closed_left_maps_true_disk hr (S.scale j) (S.scale_pos j) (S.center j) hz
    have hB := S.full_closed_disk_cap j _ hX
    refine ⟨hB,?_⟩
    have h :=
      (actual_native_hofer_Cayley_pullback_true_gradient_cap hr (S.scale_pos j) (nativeCayleyRadialDir (S.center j))
        (native_cayley_radial_dir_unit (S.center j)) (w (j+S.tail)) z hz 2
        ((hC (j+S.tail) _ hX).differentiableAt (by simp)) (show S.scale j*‖fderiv ℝ (w (j+S.tail)) (T z)‖≤2 from hB)).2
    simpa only [NNReal.coe_ofNat,show (2:ℝ)*2=4 by norm_num] using h

#print axioms actual_native_bishop_before_Cayley_contDiffAt_of_chart_target
#print axioms native_hofer_unweighted_actual_affine_coordinate_gradient_scales
#print axioms actual_native_bishop_full_chart_unweighted_gradient_selection
end CannasHarness.Smooth.Ch11HoferNativeBoundary
