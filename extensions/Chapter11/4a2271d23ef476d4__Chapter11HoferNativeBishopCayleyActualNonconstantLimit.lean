import CannasHarness.Chapter11HoferNativeCRMovingCenterOnActualTwoWindows
import CannasHarness.Chapter11HoferNativeBishopUnweightedFeedsTwoWindows

/-! The actual bounded-scaled-distance Cayley subsequence has a
tracked inverse of its original near-maximizing center. Any further
single verified two-window subsequence of the same actual curve
family keeps its derivative bound at the moving point when the
limiting center is strictly inside the fixed window union.
The witness can be taken on the genuine original open left side, and holds
after applying the very same native target chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IW" => 𝓘(ℝ,W)

theorem NativeHoferUnweightedDiskSelection.actual_Cayley_boundary_center_track
    {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (hr : 0<r)
    (B : ℝ) (hNear : ∃ᶠ j : ℕ in atTop,S.scaledDistance j≤B) :
    ∃ (τ : ℕ→ℕ) (p : P) (d : ℝ),StrictMono τ ∧ p∈nativeRoundBoundary r ∧ d∈Icc (0:ℝ) (2*r*B) ∧
      (∀ n,S.scaledDistance (τ n)≤B) ∧
      Tendsto (fun n=>nativeCayleyOriginalCenterPoint r (S.scale (τ n)) (S.center (τ n))) atTop
        (𝓝 (-(d/r),0)) ∧
      ∀ n,
        let z := nativeCayleyOriginalCenterPoint r (S.scale (τ n)) (S.center (τ n))
        z.1<0 ∧ nativeCayleyDiskChart r (S.scale (τ n)) (nativeCayleyRadialDir (S.center (τ n))) z=S.center (τ n) := by
  obtain ⟨τ,p,d,hτ,hB,hp,hd,hy,hOff,_hChart,_hLim,_hNormal⟩ :=
    actual_native_near_boundary_cayley_coordinate_subsequence hr S.center S.scale S.scale_pos
      S.scale_zero S.center_inside B hNear
  refine ⟨τ,p,d,hτ,hp,hd,hB,actual_native_Cayley_inverse_center_limit hr
    (fun n=>S.scale_pos (τ n)) (S.scale_zero.comp hτ.tendsto_atTop) hy hp hOff,?_⟩
  intro n
  obtain ⟨hz,_,hInv,_⟩ := actual_native_Cayley_original_center_inverse hr
    (S.scale_pos (τ n)) (S.center (τ n)) (S.center_inside (τ n))
  exact ⟨hz,hInv⟩

theorem native_Cayley_center_eventually_in_both_fixed_seam_windows
    (r d ε₁ ε₂ : ℝ) (p₁ p₂ : P) (hp₁ : p₁.1=0) (hp₂ : p₂.1=0)
    (h₁ : max |d/r| |p₁.2|<ε₁) (h₂ : max |d/r| |p₂.2|<ε₂)
    (z : ℕ→P) (hz : Tendsto z atTop (𝓝 (-(d/r),0))) :
    ∀ᶠ n in atTop,z n∈ball p₁ ε₁∩ball p₂ ε₂ :=
  hz.eventually ((isOpen_ball.inter isOpen_ball).mem_nhds
    ⟨(native_Cayley_inverse_center_limit_mem_fixed_seam_window r d ε₁ p₁ hp₁).mpr h₁,
     (native_Cayley_inverse_center_limit_mem_fixed_seam_window r d ε₂ p₂ hp₂).mpr h₂⟩)

theorem actual_native_nonconstant_on_original_open_left_of_true_derivative
    {U : Set P} (hU : IsOpen U) (g : P→W) (x : P) (hx : x∈U)
    (hx₀ : x∈nativeHoferCRClosedLeft) (hg : ContinuousOn g U)
    (hD : DifferentiableAt ℝ g x) (hNZ : fderiv ℝ g x≠0) :
    ∀ δ>0,∃ y∈(U∩ball x δ)∩nativeHoferCROpenLeft,g y≠g x := by
  intro δ hδ
  let V := U∩ball x δ
  let W₀ := nativeHoferCRClosedLeft∩V
  have hV : IsOpen V := hU.inter isOpen_ball
  have hx' : x∈W₀ := ⟨hx₀,hx,mem_ball_self hδ⟩
  have hUniq : UniqueDiffOn ℝ W₀ := native_hofer_CR_closed_left_uniqueDiffOn.inter hV
  by_contra! hNo
  have hLeft : EqOn g (fun _=>g x) (V∩nativeHoferCROpenLeft) := hNo
  have hClosed := native_hofer_eqOn_closed_left_of_eqOn_open_left hV
    (hg.mono (fun _ hy=>hy.1.1)) continuousOn_const hLeft
  have hEq : EqOn g (fun _=>g x) W₀ := fun _ hy=>hClosed ⟨hy.2,hy.1⟩
  have hconst : HasFDerivAt (fun _ : P=>g x) (0:L) x := hasFDerivAt_const (g x) x
  have h0 : HasFDerivWithinAt g (0:L) W₀ x := hconst.hasFDerivWithinAt.congr' hEq hx'
  exact hNZ ((hUniq x hx').eq hD.hasFDerivAt.hasFDerivWithinAt h0)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_same_chart_sequence_nonconstant_left_limit
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (height : ℝ) (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (S : NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ
      (nativeHoferBishopBeforeCayleyInChart F height Q.symm n) z‖))
    (τ : ℕ→ℕ) (hτ : StrictMono τ) (x : P)
    (hZ : Tendsto (fun n=>nativeCayleyOriginalCenterPoint r (S.scale (τ n)) (S.center (τ n))) atTop (𝓝 x))
    (p q : P) (ε₁ ε₂ : ℝ) (K' : Set W) (hK : K'⊆Q.source)
    (hx : x∈ball p ε₁∪ball q ε₂)
    (hSamplesInChart : let F' := F.reindex (fun n=>τ n+S.tail)
      ∀ n y,y∈(ball p ε₁∪ball q ε₂)∩nativeHoferCRClosedLeft→
        (nativeHoferBishopCayleyFixedHeight F' (S.center∘τ) (S.scale∘τ) height n y,
         nativeHoferBishopCayleyProjection F' (S.center∘τ) (S.scale∘τ) n y)∈Q.target)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hC : let F' := F.reindex (fun n=>τ n+S.tail)
      let v := nativeHoferBishopActualCayleyInChart F' height Q.symm (S.center∘τ) (S.scale∘τ)
      NativeHoferCRTwoWindowC1Limit p q ε₁ ε₂ K' 4 (fun n=>nativeHoferEvenOddExtension (v n)) σ g D) :
    StrictMono (fun n=>τ (σ n)+S.tail) ∧ x.1≤0 ∧
    (∀ᶠ n in atTop,nativeCayleyOriginalCenterPoint r (S.scale (τ (σ n))) (S.center (τ (σ n)))∈
      ball p ε₁∪ball q ε₂) ∧
    (1/8:ℝ)≤‖fderiv ℝ g x‖ ∧
    ∀ δ>0,∃ y∈((ball p ε₁∪ball q ε₂)∩ball x δ)∩nativeHoferCROpenLeft,
      g y≠g x ∧ Q (g y)≠Q (g x) := by
  let F' := F.reindex (fun n=>τ n+S.tail)
  let v := nativeHoferBishopActualCayleyInChart F' height Q.symm (S.center∘τ) (S.scale∘τ)
  let f := fun n=>nativeHoferEvenOddExtension (v n)
  let z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (τ n)) (S.center (τ n))
  have hL (n : ℕ) : (z n).1<0 :=
    (actual_native_Cayley_original_center_inverse hr (S.scale_pos (τ n)) (S.center (τ n)) (S.center_inside (τ n))).1
  have hx₀ : x∈nativeHoferCRClosedLeft :=
    (isClosed_le (continuous_fst : Continuous (fun z : P=>z.1)) continuous_const).mem_of_tendsto hZ
      (Eventually.of_forall (fun n=>(hL n).le))
  have hInside : ∀ᶠ n in atTop,z n∈ball p ε₁∪ball q ε₂ :=
    hZ.eventually ((isOpen_ball.union isOpen_ball).mem_nhds hx)
  have hLower : ∀ᶠ n in atTop,(1/8:ℝ)≤‖fderiv ℝ (f n) (z n)‖ := by
    filter_upwards [hInside] with n hn
    let j := τ n
    let b := S.center j
    let T := nativeCayleyDiskChart r (S.scale j) (nativeCayleyRadialDir b)
    let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm (j+S.tail)
    have hb₀ : b∈nativeHoferRoundClosedDisk r := native_hofer_round_disk_subset_closed r (S.center_inside j)
    have hT : T (z n)=b :=
      (actual_native_Cayley_original_center_inverse hr (S.scale_pos j) b (S.center_inside j)).2.2.1
    have hImg := hSamplesInChart n (z n) ⟨hn,(hL n).le⟩
    change (F.height (j+S.tail) (T (z n))-(F.boundaryHeight (j+S.tail)-height),
      F.projection (j+S.tail) (T (z n)))∈Q.target at hImg
    rw [hT] at hImg
    have hw : DifferentiableAt ℝ w b := (actual_native_bishop_before_Cayley_contDiffAt_of_chart_target
      F height Q hQ (j+S.tail) b hb₀ hImg).differentiableAt (by simp)
    exact actual_native_Cayley_reflected_gradient_lower_at_original_center hr (S.scale_pos j)
      b (S.center_inside j) w hw (S.center_normalized j)
  have hs := hC.first.strict_subsequence
  have hTrack : Tendsto (fun n=>z (σ n)) atTop (𝓝 x) := hZ.comp hs.tendsto_atTop
  obtain ⟨hStay,hNorm,_⟩ := hC.actual_nonconstant_from_moving_jet_bound z x hx hTrack (1/8) (by norm_num)
    (hs.tendsto_atTop.eventually hLower)
  have hD : DifferentiableAt ℝ g x := (hC.actual_union_derivative x hx).differentiableAt
  have hNe : fderiv ℝ g x≠0 := by
    intro h₀
    rw [h₀,norm_zero] at hNorm
    norm_num at hNorm
  have hIm (y : P) (hy : y∈ball p ε₁∪ball q ε₂) : g y∈Q.source := hK
    (hy.elim (fun hy=>hC.first.values_in_range (ball_subset_closedBall hy))
      (fun hy=>hC.second.values_in_range (ball_subset_closedBall hy)))
  refine ⟨fun _ _ hy=>Nat.add_lt_add_right (hτ (hs hy)) _,hx₀,hStay,hNorm,?_⟩
  intro δ hδ
  obtain ⟨y,hy,hNe'⟩ := actual_native_nonconstant_on_original_open_left_of_true_derivative
    (isOpen_ball.union isOpen_ball) g x hx hx₀ hC.actual_union_c1.continuousOn hD hNe δ hδ
  exact ⟨y,hy,hNe',fun he=>hNe' (Q.injOn (hIm y hy.1.1) (hIm x hx) he)⟩

#print axioms NativeHoferUnweightedDiskSelection.actual_Cayley_boundary_center_track
#print axioms native_Cayley_center_eventually_in_both_fixed_seam_windows
#print axioms actual_native_nonconstant_on_original_open_left_of_true_derivative
#print axioms actual_native_bishop_Cayley_same_chart_sequence_nonconstant_left_limit
end CannasHarness.Smooth.Ch11HoferNativeBubble
