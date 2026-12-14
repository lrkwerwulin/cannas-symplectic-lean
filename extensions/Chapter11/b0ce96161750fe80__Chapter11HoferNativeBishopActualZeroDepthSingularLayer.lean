import CannasHarness.Chapter11HoferNativeBishopZeroHorizontalConstantNativeLimit
import CannasHarness.Chapter11HoferNativeBishopZeroDepthOriginalObservedPoint

/-! The actual singular zero-depth alternative is a concentration
diagnostic: the same native open-left limit is constant and has
zero genuine cutoff energy, although the normalized moving strict-left
jets of the original rows remain nonzero. No uniform boundary C1,
no contradictory conclusion, and no characteristic singular exclusion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "left" => nativeHoferCROpenLeft
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

omit [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V] [T2Space M] [CompactSpace M] in
theorem actual_zero_depth_original_observed_operators_do_not_uniformly_decay_at_seam
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hd : L.d=0)
    (ψ : ℕ→ℕ) (hψ : StrictMono ψ) (R : ℝ) (hR : 0<R) :
    ¬TendstoUniformlyOn
      (fun n=>fderiv ℝ (L.actualMovingOriginalCayleyObservation (ψ n)))
      (fun _ : P=>(0:P→L[ℝ](ℝ×V))) atTop (ball (0:P) R∩left) := by
  intro hU
  let Z := fun n=>L.actualMovingOriginalCayleyPoint (ψ n)
  have hZ : Tendsto Z atTop (𝓝 (0:P)) :=
    (L.actual_zero_depth_moving_original_center_converges_to_seam_and_height hd).1.comp hψ.tendsto_atTop
  have hM : ∀ᶠ n in atTop,Z n∈ball (0:P) R∩left :=
    (hZ.eventually (isOpen_ball.mem_nhds (mem_ball_self hR))).mono
      (fun n hn=>⟨hn,(L.actual_unscaled_moving_center_observation_jet_lower hr hj (ψ n)).1⟩)
  have hE := Metric.tendstoUniformlyOn_iff.mp hU (1/32:ℝ) (by norm_num)
  have hBad : ∀ᶠ (_ : ℕ) in atTop,False := by
    filter_upwards [hM,hE] with n hn hB
    have hLower := (L.actual_unscaled_moving_center_observation_jet_lower hr hj (ψ n)).2
    have hSmall := hB (Z n) hn
    change dist 0 (fderiv ℝ (L.actualMovingOriginalCayleyObservation (ψ n)) (Z n))<1/32 at hSmall
    rw [dist_zero_left] at hSmall
    linarith only [hLower,hSmall]
  obtain ⟨_n,hFalse⟩ := hBad.exists
  exact hFalse

theorem actual_singular_zero_depth_same_native_limit_and_original_observed_layer
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : L.d=0)
    {O : Set P} (hO : IsOpen O) (hK : IsCompact K) (hKO : K⊆O)
    (hι : ContMDiffOn IP IE ∞ ι O) (hFill : InjOn ι K) (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (c : P) (hc : c∈K) (hEc : ι c=L.v 0)
    (hSing : ∀ v : P,Form.eval₁ α (ι c) (mfderiv IP IE ι c v)=0) :
    let k := fun n=>σ (L.τ n)
    let ρ := fun n=>S.scale (k n)
    let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (S.center (k n)))
    let f := fun n=>F.filling (k n+S.tail) (T n 0)
    let a := fun z=>(L.g z).1
    let H := nativeHalfHorizontalDensity α X (fun p v=>J p v) L.v
    let Z := L.actualMovingOriginalCayleyPoint
    (∀ n,f n∈K) ∧ Tendsto f atTop (𝓝[K] c) ∧
    Tendsto (fun n=>nativeCharacteristicColumnMax α ι (f n)) atTop (𝓝 0) ∧
    (∃ C>0,∀ n,‖fderiv ℝ (fun z=>F.filling (k n+S.tail) (T n z)) (0:P) domainT‖≤C) ∧
    Tendsto (fun n=>ρ n*nativeHoferOriginalOutwardHeightJet r (F.height (k n+S.tail)) (T n 0)) atTop (𝓝 0) ∧
    (∀ z∈left,H z=0) ∧ (∫⁻ z in left,ENNReal.ofReal (H z) ∂volume)=0 ∧
    (∀ t>0,let x : P := (-t,0)
      a x=A ∧ fderiv ℝ a x=0 ∧ mfderiv IP IE L.v x=0) ∧
    (∀ W : Set P,IsCompact W→W⊆left→
      Tendsto (fun n=>∫ y in T n '' W,nativeHoferBishopOriginalHorizontal F (k n+S.tail) y) atTop (𝓝 0)) ∧
    (∀ z∈nativeBishopClosedCayleyLeft,L.g z=(A,j (ι c)) ∧ L.v z=ι c) ∧
    (∀ z∈left,fderiv ℝ L.g z=0 ∧ fderiv ℝ a z=0 ∧ mfderiv IP IE L.v z=0) ∧
    (∀ φ : AdmissibleHoferCutoff,
      (∫⁻ z in left,ENNReal.ofReal (actualHoferDensity α L.v a φ.toFun z) ∂volume)=0) ∧
    Tendsto Z atTop (𝓝 (0:P)) ∧
    Tendsto (fun n=>F.boundaryHeight (k n+S.tail)-F.height (k n+S.tail) (S.center (k n))) atTop (𝓝 0) ∧
    (∀ n,Z n∈left ∧ T n (Z n)=S.center (k n) ∧
      (1/16:ℝ)≤‖fderiv ℝ (L.actualMovingOriginalCayleyObservation n) (Z n)‖) ∧
    ∀ (ψ : ℕ→ℕ),StrictMono ψ→∀ R>0,
      ¬TendstoUniformlyOn (fun n=>fderiv ℝ (L.actualMovingOriginalCayleyObservation (ψ n)))
        (fun _ : P=>(0:P→L[ℝ](ℝ×V))) atTop (ball (0:P) R∩left) := by
  let k := fun n=>σ (L.τ n)
  let ρ := fun n=>S.scale (k n)
  let b := fun n=>S.center (k n)
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let F' := F.reindex (fun n=>k n+S.tail)
  obtain ⟨hF,hLim,hCol,hCap,hD⟩ := L.actual_singular_filling_origin_original_prechart_normal_height_decay
    hr hj hInj hα hX hJJ hO hK hKO hι hFill hImm c hc hEc hSing
  have hScale (n : ℕ) :
      fderiv ℝ (fun z=>(L.trueOriginCayleyRows n z).1) (0:P) domainS=
        ρ n*nativeHoferOriginalOutwardHeightJet r (F.height (k n+S.tail)) (T n 0) := by
    have h := actual_native_bishop_Cayley_seam_original_outward_height_scale F' hr b ρ
      (fun m=>S.scale_pos (k m)) A n (0:P) rfl
    have hCoef : nativeHoferCayleySeamNormalFactor r (ρ n) ((0:P).2)=ρ n := by
      simp [nativeHoferCayleySeamNormalFactor]
    rw [hCoef] at h
    exact h
  obtain ⟨hH,hE,hAxis,hArea⟩ := L.actual_original_origin_normal_decay_forces_true_open_left_zero_horizontal
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hD
  have hX₀ : (-1,0)∈left := by norm_num [nativeHoferCROpenLeft]
  obtain ⟨hClosed,hZero,hCut⟩ := L.actual_zero_horizontal_and_true_interior_ceiling_force_same_closed_left_constant
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hH (-1,0) hX₀ (hAxis 1 zero_lt_one).1
  obtain ⟨hZ,hGap⟩ := L.actual_zero_depth_moving_original_center_converges_to_seam_and_height hd
  refine ⟨hF,hLim,hCol,hCap,hD.congr hScale,hH,hE,hAxis,hArea,?_,hZero,hCut,hZ,hGap,?_,?_⟩
  · intro z hz
    rw [hEc]
    exact hClosed z hz
  · intro n
    have hL := L.actual_unscaled_moving_center_observation_jet_lower hr hj n
    exact ⟨hL.1,(L.selected_points_strict_and_exact n).2,hL.2⟩
  · exact L.actual_zero_depth_original_observed_operators_do_not_uniformly_decay_at_seam hr hj hd

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_zero_depth_original_observed_operators_do_not_uniformly_decay_at_seam
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_singular_zero_depth_same_native_limit_and_original_observed_layer
end CannasHarness.Smooth.Ch11HoferNativeBubble
