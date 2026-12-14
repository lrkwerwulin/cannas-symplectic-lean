import CannasHarness.Chapter11HoferNativeCayleySelectedCenterRegimes

/-! Retain the original unweighted blowing-up center under the same
true Cayley/target chart and given fixed-window C1 subsequence. Its
exact derivative factor k² sharpens the older global 1/8 bound
near the original disk circle. Neither the window nor a C1
extraction is constructed here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27800000
set_option synthInstance.maxHeartbeats 1750000
noncomputable section
open Set Metric Filter Function Manifold Complex
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IW" => 𝓘(ℝ,W)

theorem actual_native_Cayley_reflected_exact_center_gradient_bound_by_current_factor
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (b : P) (hb : b∈nativeHoferRoundDisk r)
    (w : P→W) (hw : DifferentiableAt ℝ w b) (hNormalized : ρ*‖fderiv ℝ w b‖=1) :
    let k := nativeCayleyCenterEndFactor r ρ b
    let z := nativeCayleyOriginalCenterPoint r ρ b
    let T := nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b)
    k^2/2≤‖fderiv ℝ (nativeHoferEvenOddExtension (w∘T)) z‖ := by
  let k := nativeCayleyCenterEndFactor r ρ b
  let z := nativeCayleyOriginalCenterPoint r ρ b
  let q := nativeCayleyRadialDir b
  let η := q*(k:ℂ)^2
  let T := nativeCayleyDiskChart r ρ q
  let A := ρ • fderiv ℝ w b
  let B := nativeCayleyProdMultiplier η
  let Bi := nativeCayleyProdMultiplier η⁻¹
  let f := nativeHoferEvenOddExtension (w∘T)
  obtain ⟨hz,_,hT,_,_⟩ := actual_native_Cayley_original_center_inverse hr hρ b hb
  obtain ⟨hDT,hI,_⟩ := actual_native_Cayley_inverse_center_normalized_operator hr hρ b hb
  have hk : 0<k := (show 0<(1/2:ℝ) by norm_num).trans_le
    (native_Cayley_original_center_factors hr hρ b hb).2.2.1
  have hη : ‖η‖=k^2 := by
    dsimp only [η,q]
    rw [norm_mul,native_cayley_radial_dir_unit,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,one_mul]
  have hBi : ‖Bi‖≤2/k^2 := by
    calc
      _≤2*‖η⁻¹‖ := native_hofer_Cayley_multiplier_norm_le _
      _=_ := by rw [norm_inv,hη,div_eq_mul_inv]
  have hT' : T z=b := hT
  have hDT' : fderiv ℝ T z=ρ • B := hDT
  have hb' : DifferentiableAt ℝ w (T z) := hT'.symm ▸ hw
  have hChain := hb'.hasFDerivAt.comp z (native_cayley_left_hasFDerivAt hr hρ q z hz.le)
  have hCL : (fderiv ℝ w (T z)).comp
      (nativeCayleyProdMultiplier (nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z)))=A.comp B := by
    rw [←(native_cayley_left_hasFDerivAt hr hρ q z hz.le).fderiv]
    change (fderiv ℝ w (T z)).comp (fderiv ℝ T z)=A.comp B
    rw [hT',hDT']
    apply ContinuousLinearMap.ext
    intro u
    simp [A,B,η]
  have hEv : f=ᶠ[𝓝 z] (w∘T) :=
    mem_of_superset (native_hofer_CR_open_left_isOpen.mem_nhds hz)
      (fun u hu=>native_hofer_even_odd_left _ (show u.1≤0 from (show u.1<0 from hu).le))
  have hD : fderiv ℝ f z=A.comp B :=
    hEv.fderiv_eq.trans (hChain.fderiv.trans hCL)
  have hL : B.comp Bi=ContinuousLinearMap.id ℝ P := hI
  have hEq : (fderiv ℝ f z).comp Bi=A := by
    rw [hD,ContinuousLinearMap.comp_assoc,hL,ContinuousLinearMap.comp_id]
  have hA : ‖A‖=1 := by
    change ‖ρ • fderiv ℝ w b‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hNormalized]
  have hS : 1≤‖fderiv ℝ f z‖*(2/k^2) := by
    calc
      1=‖(fderiv ℝ f z).comp Bi‖ := by rw [hEq,hA]
      _≤‖fderiv ℝ f z‖*‖Bi‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤‖fderiv ℝ f z‖*(2/k^2) := mul_le_mul_of_nonneg_left hBi (norm_nonneg _)
  have hS' : k^2≤2*‖fderiv ℝ f z‖ := by
    have e : ‖fderiv ℝ f z‖*(2/k^2)=(2*‖fderiv ℝ f z‖)/k^2 := by ring
    rw [e,le_div_iff₀ (sq_pos_of_pos hk),one_mul] at hS
    exact hS
  change k^2/2≤‖fderiv ℝ f z‖
  linarith

theorem NativeHoferCRFixedWindowC1Limit.actual_jets_at_same_moving_points
    {p : P} {γ : ℝ} {C : Set W} {N : NNReal} {f : ℕ→P→W}
    {σ : ℕ→ℕ} {g : P→W} {D : P→L}
    (H : NativeHoferCRFixedWindowC1Limit p γ C N f σ g D)
    (z : ℕ→P) (x : P) (hx : x∈ball p γ)
    (hz : Tendsto (fun n=>z (σ n)) atTop (𝓝 x)) :
    Tendsto (fun n=>fderiv ℝ (f (σ n)) (z (σ n))) atTop (𝓝 (fderiv ℝ g x)) := by
  have hDC : ContinuousAt D x :=
    (H.derivatives_continuous x (ball_subset_closedBall hx)).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
  have hDlim : Tendsto (fun n=>D (z (σ n))) atTop (𝓝 (D x)) := hDC.tendsto.comp hz
  have hIn : ∀ᶠ n in atTop,z (σ n)∈closedBall p γ :=
    hz.eventually (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
  rw [(H.has_derivative x hx).fderiv]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hIn,Metric.tendstoUniformlyOn_iff.mp H.derivatives_uniform _ (half_pos hε),
    Metric.tendsto_nhds.mp hDlim _ (half_pos hε)] with n hn ha hb
  have he : dist (fderiv ℝ (f (σ n)) (z (σ n))) (D (z (σ n)))<ε/2 := by
    rw [dist_comm]
    exact ha _ hn
  exact (dist_triangle _ _ _).trans_lt (by linarith)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_selected_center_finite_positive_depth_in_given_C1_window
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (height : ℝ) (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IC IW ∞ Q.symm Q.target)
    (S : NativeHoferUnweightedDiskSelection r (fun n z=>‖fderiv ℝ
      (nativeHoferBishopBeforeCayleyInChart F height Q.symm n) z‖))
    (p : P) (hp : p.1=0) (γ d : ℝ) (hd : 0<d) (hCap : max d |p.2|<γ)
    (C : Set W) (N : NNReal) (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let F' := F.reindex (fun n=>n+S.tail)
      let v := nativeHoferBishopActualCayleyInChart F' height Q.symm S.center S.scale
      NativeHoferCRFixedWindowC1Limit p γ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hImg : let F' := F.reindex (fun n=>n+S.tail)
      ∀ n z,z∈ball p γ∩nativeHoferCROpenLeft→
        (nativeHoferBishopCayleyFixedHeight F' S.center S.scale height (σ n) z,
          nativeHoferBishopCayleyProjection F' S.center S.scale (σ n) z)∈Q.target)
    (hDepth : Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))) atTop (𝓝 d)) :
    let Z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (σ n)) (S.center (σ n))
    let x : P := (-d,0)
    StrictMono (fun n=>σ n+S.tail) ∧
      Tendsto Z atTop (𝓝 x) ∧
      (∀ n,Z n∈nativeHoferCROpenLeft ∧ nativeCayleyDiskChart r (S.scale (σ n))
        (nativeCayleyRadialDir (S.center (σ n))) (Z n)=S.center (σ n)) ∧
      x∈ball p γ∩nativeHoferCROpenLeft ∧
      (∃ ε>0,∀ᶠ n in atTop,Z n∈closedBall p (γ-ε) ∧ (Z n).1≤ -ε) ∧
      (1/2:ℝ)≤‖fderiv ℝ g x‖ := by
  let F' := F.reindex (fun n=>n+S.tail)
  let f := fun n=>nativeHoferEvenOddExtension
    (nativeHoferBishopActualCayleyInChart F' height Q.symm S.center S.scale n)
  let z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale n) (S.center n)
  let x : P := (-d,0)
  let Kf := fun n=>nativeCayleyCenterEndFactor r (S.scale (σ n)) (S.center (σ n))
  have hσ := hLim.strict_subsequence
  obtain ⟨_,hK,hZ⟩ := actual_native_Cayley_selected_center_tends_from_direct_radial_depth hr
    (S.center∘σ) (S.scale∘σ) (fun n=>S.scale_pos (σ n)) (S.scale_zero.comp hσ.tendsto_atTop)
    (fun n=>S.center_inside (σ n)) d hDepth
  obtain ⟨hx,hMargin⟩ := native_hofer_actual_radial_center_common_strict_left_margin p hp γ d hd hCap
    (z∘σ) hZ
  have hActual (n : ℕ) : z (σ n)∈nativeHoferCROpenLeft ∧ nativeCayleyDiskChart r (S.scale (σ n))
      (nativeCayleyRadialDir (S.center (σ n))) (z (σ n))=S.center (σ n) := by
    obtain ⟨hz,_,hEq,_,_⟩ := actual_native_Cayley_original_center_inverse hr
      (S.scale_pos (σ n)) (S.center (σ n)) (S.center_inside (σ n))
    exact ⟨hz,hEq⟩
  have hLower : ∀ᶠ n in atTop,(Kf n)^2/2≤‖fderiv ℝ (f (σ n)) (z (σ n))‖ := by
    filter_upwards [hZ.eventually ((isOpen_ball.inter native_hofer_CR_open_left_isOpen).mem_nhds hx)] with n hn
    let j := σ n
    let b := S.center j
    let T := nativeCayleyDiskChart r (S.scale j) (nativeCayleyRadialDir b)
    let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm (j+S.tail)
    have hI := hImg n (z j) hn
    have hb : b∈nativeHoferRoundClosedDisk r := native_hofer_round_disk_subset_closed r (S.center_inside j)
    change (F.height (j+S.tail) (T (z j))-(F.boundaryHeight (j+S.tail)-height),
      F.projection (j+S.tail) (T (z j)))∈Q.target at hI
    rw [show T (z j)=b from (hActual n).2] at hI
    have hw : DifferentiableAt ℝ w b :=
      (actual_native_bishop_before_Cayley_contDiffAt_of_chart_target F height Q hQ (j+S.tail)
        b hb hI).differentiableAt (by simp)
    exact actual_native_Cayley_reflected_exact_center_gradient_bound_by_current_factor hr
      (S.scale_pos j) b (S.center_inside j) w hw (S.center_normalized j)
  have hJ := hLim.actual_jets_at_same_moving_points z x hx.1 hZ
  have hKL : Tendsto (fun n=>(Kf n)^2/2) atTop (𝓝 ((1:ℝ)/2)) := by
    have hp' : Tendsto Kf atTop (𝓝 (1:ℝ)) := hK
    simpa only [one_pow] using (hp'.pow 2).div_const 2
  exact ⟨fun _ _ hn=>Nat.add_lt_add_right (hσ hn) _,hZ,hActual,hx,hMargin,
    le_of_tendsto_of_tendsto hKL hJ.norm hLower⟩

#print axioms actual_native_Cayley_reflected_exact_center_gradient_bound_by_current_factor
#print axioms NativeHoferCRFixedWindowC1Limit.actual_jets_at_same_moving_points
#print axioms actual_native_bishop_same_selected_center_finite_positive_depth_in_given_C1_window
end CannasHarness.Smooth.Ch11HoferNativeBoundary
