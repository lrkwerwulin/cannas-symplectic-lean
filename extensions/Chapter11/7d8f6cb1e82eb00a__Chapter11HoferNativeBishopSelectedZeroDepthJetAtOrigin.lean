import CannasHarness.Chapter11HoferNativeBishopActualMovingCenterFixedMargin

/-! At radial depth zero the actual selected centers remain strictly
left in each prelimit but move to the true original seam at the
origin. On the given C¹ window the same actual jet still survives,
without a strictly-left limiting buffer or a different subsequence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24400000
set_option synthInstance.maxHeartbeats 1520000
noncomputable section
open Set Filter Function Metric Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IW" => 𝓘(ℝ,W)

theorem NativeHoferCRFixedWindowC1Limit.restrict_to_true_closed_subwindow
    {p q : P} {γ δ : ℝ} {C : Set W} {N : NNReal} {f : ℕ→P→W}
    {σ : ℕ→ℕ} {g : P→W} {D : P→L}
    (H : NativeHoferCRFixedWindowC1Limit p γ C N f σ g D)
    (h : closedBall q δ⊆ball p γ) :
    NativeHoferCRFixedWindowC1Limit q δ C N f σ g D := by
  have hC := h.trans (show ball p γ⊆closedBall p γ from ball_subset_closedBall)
  have hO := (show ball q δ⊆closedBall q δ from ball_subset_closedBall).trans h
  exact ⟨H.strict_subsequence,H.values_continuous.mono hC,H.derivatives_continuous.mono hC,
    H.values_in_range.mono_left hC,fun x hx=>H.derivatives_bounded x (hC hx),
    H.values_uniform.mono hC,H.derivatives_uniform.mono hC,
    fun x hx=>H.has_derivative x (hO hx),H.c1.mono hO⟩

theorem native_hofer_fixed_window_contains_small_actual_seam_closed_ball
    (p : P) (γ : ℝ) (h : (0:P)∈ball p γ) :
    ∃ δ>0,closedBall (0:P) δ⊆ball p γ := by
  let δ := (γ-dist (0:P) p)/2
  have hδ : 0<δ := half_pos (sub_pos.mpr h)
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have ht := dist_triangle x (0:P) p
  have hdx : dist x (0:P)≤δ := hx
  have hPos : dist (0:P) p<γ := h
  change dist x p<γ
  dsimp [δ] at hdx
  linarith

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_selected_chart_center_pointwise_retains_jet
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (height : ℝ) (Q : OpenPartialHomeomorph W (ℝ×M)) (hQ : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (S : NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ
      (nativeHoferBishopBeforeCayleyInChart F height Q.symm n) z‖))
    (j : ℕ)
    (hImg : let F' := F.reindex (fun n=>n+S.tail)
      let z := nativeCayleyOriginalCenterPoint r (S.scale j) (S.center j)
      (nativeHoferBishopCayleyFixedHeight F' S.center S.scale height j z,
        nativeHoferBishopCayleyProjection F' S.center S.scale j z)∈Q.target) :
    let F' := F.reindex (fun n=>n+S.tail)
    let z := nativeCayleyOriginalCenterPoint r (S.scale j) (S.center j)
    let f := nativeHoferEvenOddExtension
      (nativeHoferBishopActualCayleyInChart F' height Q.symm S.center S.scale j)
    (nativeCayleyCenterEndFactor r (S.scale j) (S.center j))^2/2≤‖fderiv ℝ f z‖ := by
  let b := S.center j
  let z := nativeCayleyOriginalCenterPoint r (S.scale j) b
  let T := nativeCayleyDiskChart r (S.scale j) (nativeCayleyRadialDir b)
  let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm (j+S.tail)
  have hT : T z=b :=
    (actual_native_Cayley_original_center_inverse hr (S.scale_pos j) b (S.center_inside j)).2.2.1
  have hb : b∈nativeHoferRoundClosedDisk r := native_hofer_round_disk_subset_closed r (S.center_inside j)
  have hI : (F.height (j+S.tail) (T z)-(F.boundaryHeight (j+S.tail)-height),
      F.projection (j+S.tail) (T z))∈Q.target := hImg
  rw [hT] at hI
  have hw : DifferentiableAt ℝ w b :=
    (actual_native_bishop_before_Cayley_contDiffAt_of_chart_target F height Q hQ (j+S.tail)
      b hb hI).differentiableAt (by simp)
  exact actual_native_Cayley_reflected_exact_center_gradient_bound_by_current_factor hr
    (S.scale_pos j) b (S.center_inside j) w hw (S.center_normalized j)

theorem actual_native_bishop_same_selected_zero_depth_jet_at_true_seam_origin
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (height : ℝ) (Q : OpenPartialHomeomorph W (ℝ×M)) (hQ : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (S : NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ
      (nativeHoferBishopBeforeCayleyInChart F height Q.symm n) z‖))
    (p : P) (γ : ℝ) (hOrigin : (0:P)∈ball p γ)
    (C : Set W) (N : NNReal) (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let F' := F.reindex (fun n=>n+S.tail)
      let v := nativeHoferBishopActualCayleyInChart F' height Q.symm S.center S.scale
      NativeHoferCRFixedWindowC1Limit p γ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hImg : let F' := F.reindex (fun n=>n+S.tail)
      ∀ n z,z∈ball p γ∩nativeHoferCROpenLeft→
        (nativeHoferBishopCayleyFixedHeight F' S.center S.scale height (σ n) z,
          nativeHoferBishopCayleyProjection F' S.center S.scale (σ n) z)∈Q.target)
    (hDepth : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop (𝓝 0)) :
    let Z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (σ n)) (S.center (σ n))
    StrictMono (fun n=>σ n+S.tail) ∧ Tendsto Z atTop (𝓝 (0:P)) ∧
      (∀ n,Z n∈nativeHoferCROpenLeft ∧ nativeCayleyDiskChart r (S.scale (σ n))
        (nativeCayleyRadialDir (S.center (σ n))) (Z n)=S.center (σ n)) ∧
      (∀ᶠ n in atTop,Z n∈ball p γ∩nativeHoferCROpenLeft) ∧ (1/2:ℝ)≤‖fderiv ℝ g 0‖ := by
  let F' := F.reindex (fun n=>n+S.tail)
  let f := fun n=>nativeHoferEvenOddExtension
    (nativeHoferBishopActualCayleyInChart F' height Q.symm S.center S.scale n)
  let z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale n) (S.center n)
  let Kf := fun n=>nativeCayleyCenterEndFactor r (S.scale (σ n)) (S.center (σ n))
  have hσ := hLim.strict_subsequence
  obtain ⟨_,hK,hZ⟩ := actual_native_Cayley_selected_center_tends_from_direct_radial_depth hr
    (S.center∘σ) (S.scale∘σ) (fun n=>S.scale_pos (σ n)) (S.scale_zero.comp hσ.tendsto_atTop)
    (fun n=>S.center_inside (σ n)) 0 hDepth
  have hZ₀ : Tendsto (fun n=>z (σ n)) atTop (𝓝 (0:P)) := by
    have hZero : ((-(0:ℝ),0):P)=0 := by simp
    rwa [hZero] at hZ
  have hActual (n : ℕ) : z (σ n)∈nativeHoferCROpenLeft ∧ nativeCayleyDiskChart r (S.scale (σ n))
      (nativeCayleyRadialDir (S.center (σ n))) (z (σ n))=S.center (σ n) := by
    obtain ⟨hz,_,hEq,_,_⟩ := actual_native_Cayley_original_center_inverse hr
      (S.scale_pos (σ n)) (S.center (σ n)) (S.center_inside (σ n))
    exact ⟨hz,hEq⟩
  have hStay : ∀ᶠ n in atTop,z (σ n)∈ball p γ∩nativeHoferCROpenLeft :=
    (hZ₀.eventually (isOpen_ball.mem_nhds hOrigin)).mono (fun n hn=>⟨hn,(hActual n).1⟩)
  have hLower : ∀ᶠ n in atTop,(Kf n)^2/2≤‖fderiv ℝ (f (σ n)) (z (σ n))‖ :=
    hStay.mono (fun n hn=>actual_native_bishop_original_selected_chart_center_pointwise_retains_jet
      F hr height Q hQ S (σ n) (hImg n (z (σ n)) hn))
  have hJet := hLim.actual_jets_at_same_moving_points z 0 hOrigin hZ₀
  have hKL : Tendsto (fun n=>(Kf n)^2/2) atTop (𝓝 ((1:ℝ)/2)) := by
    have hp' : Tendsto Kf atTop (𝓝 (1:ℝ)) := hK
    simpa only [one_pow] using (hp'.pow 2).div_const 2
  exact ⟨fun _ _ hn=>Nat.add_lt_add_right (hσ hn) _,hZ₀,hActual,hStay,
    le_of_tendsto_of_tendsto hKL hJet.norm hLower⟩

#print axioms NativeHoferCRFixedWindowC1Limit.restrict_to_true_closed_subwindow
#print axioms native_hofer_fixed_window_contains_small_actual_seam_closed_ball
#print axioms actual_native_bishop_original_selected_chart_center_pointwise_retains_jet
#print axioms actual_native_bishop_same_selected_zero_depth_jet_at_true_seam_origin
end CannasHarness.Smooth.Ch11HoferNativeBoundary
