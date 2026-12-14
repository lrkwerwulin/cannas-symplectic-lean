import CannasHarness.Chapter11HoferNativeBishopGivenRegularSeedTrueWindow
import CannasHarness.Chapter11HoferNativeBishopZeroDepthFixedVerticalHeight
import CannasHarness.Chapter11HoferNativeBishopActualReflectedHeightDerivative
import CannasHarness.Chapter11HoferNativeC1ActualOriginalCRAtSeam
import CannasHarness.Chapter11HoferNativeC1FixedHeightSeamJets

/-! Actual zero-depth branch at a regular compact filling limit.
The reflected C1 extension is derived from the actual regular seed,
not supplied. The original normalized moving jets survive at the
seam. Fixed strict-left vertical probes (not the moving centers)
give actual positive heights gaps, and the true tangent barrier
gives positive normal/contact slope at the same original origin. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function Manifold Bundle Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

omit [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V] in
def VerifiedZeroDepthRegularOriginalSeam (B : NativeBishopActualRegularOriginWindow L U) : Prop :=
    ∃ R>0,R<B.R ∧ ∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W) (Dg : P→P→L[ℝ]W),
      let γ := R/128
      let Q := B.originChart
      let a := fun z=>(Q (g z)).1
      let u := fun z=>(Q (g z)).2
      let w := B.originFullActualObservation∘g
      let k := fun n=>ψ n+n₀
      let m := fun n=>σ (L.τ (k n))
      let Z := fun n=>L.actualMovingOriginalCayleyPoint (k n)
      let T := fun n=>nativeCayleyDiskChart r (S.scale (m n)) (nativeCayleyRadialDir (S.center (m n)))
      let aS := fderiv ℝ a (0:P) domainS
      let uT := mfderiv IP IE u (0:P) domainT
      let ν := fun n=>fderiv ℝ (fun z=>(L.trueOriginCayleyRows (k n) z).1) (0:P) domainS
      let out := fun n=>nativeHoferOriginalOutwardHeightJet r (F.height (m n+S.tail)) (T n 0)
      NativeHoferCRFixedWindowC1Limit (0:P) γ (closedBall (0:W) B.δ) B.speed.toNNReal
        (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg ∧
      StrictMono (fun n=>m n+S.tail) ∧
      ContMDiffOn IP IC 1 (fun z=>Q (g z)) (ball (0:P) γ) ∧
      EqOn (fun z=>Q (g z)) L.trueOriginCayleyLimit (closedBall (0:P) γ∩nativeBishopClosedCayleyLeft) ∧
      (∀ n,(Z n).1<0 ∧ T n (Z n)=S.center (m n)) ∧
      Tendsto Z atTop (𝓝 (0:P)) ∧
      (∀ᶠ n in atTop,Z n∈ball (0:P) γ∩nativeHoferCROpenLeft) ∧
      Tendsto (fun n=>F.boundaryHeight (m n+S.tail)-F.height (m n+S.tail) (S.center (m n))) atTop (𝓝 0) ∧
      Tendsto (fun n=>fderiv ℝ (L.actualMovingOriginalCayleyObservation (k n)) (Z n))
        atTop (𝓝 (fderiv ℝ w (0:P))) ∧
      (1/16:ℝ)≤‖fderiv ℝ w (0:P)‖ ∧
      (∀ ε>0,∃ t∈Ioo (0:ℝ) ε,
        let x : P := (-t,0)
        x∈ball (0:P) γ∩nativeHoferCROpenLeft ∧
        (1/32:ℝ)<‖fderiv ℝ L.g x‖ ∧ 0<A-(L.g x).1 ∧
        ∃ e>0,∀ᶠ n in atTop,e≤F.boundaryHeight (m n+S.tail)-F.height (m n+S.tail) (T n x)) ∧
      a 0=A ∧ u 0=ι B.c ∧ CylindricalCRAt α X (J (u 0)) u a (0:P) ∧
      fderiv ℝ a (0:P) domainT=0 ∧
      0<aS ∧ aS=Form.eval₁ α (u 0) uT ∧
      uT=aS • (show E from X.atPoint (u 0))+J (u 0) (mfderiv IP IE u (0:P) domainS) ∧
      Tendsto ν atTop (𝓝 aS) ∧ Tendsto out atTop atTop ∧
      ∃ η>0,η≤aS ∧ ∀ᶠ n in atTop,T n 0∈nativeRoundBoundary r ∧ η≤ν n ∧ η/(S.scale (m n))≤out n

theorem actual_zero_depth_regular_origin_seam_from_original_selection
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : L.d=0) : B.VerifiedZeroDepthRegularOriginalSeam := by
  obtain ⟨R,hR,hRB,n₀,ψ,g,Dg,hG,hOrig,_hCoord,hNative,hExact,_hReal,hCR⟩ :=
    B.actual_same_native_origin_limit_has_C1_extension_via_true_reflection hr hX hJ hJJ
  let γ := R/128
  let Ω := ball (0:P) γ
  let Q := B.originChart
  let a := fun z=>(Q (g z)).1
  let u := fun z=>(Q (g z)).2
  let k := fun n=>ψ n+n₀
  let m := fun n=>σ (L.τ (k n))
  let T := fun n=>nativeCayleyDiskChart r (S.scale (m n)) (nativeCayleyRadialDir (S.center (m n)))
  let aS := fderiv ℝ a (0:P) domainS
  let ν := fun n=>fderiv ℝ (fun z=>(L.trueOriginCayleyRows (k n) z).1) (0:P) domainS
  let out := fun n=>nativeHoferOriginalOutwardHeightJet r (F.height (m n+S.tail)) (T n 0)
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hγR : γ≤B.R := by dsimp [γ]; linarith
  have hz : (0:P)∈Ω := mem_ball_self hγ
  have hLeft : ((0:P).1≤0) := le_rfl
  have hK : StrictMono k := fun _ _ h=>Nat.add_lt_add_right (hG.strict_subsequence h) _
  have hZ := L.actual_zero_depth_moving_original_center_converges_to_seam_and_height hd
  obtain ⟨hIn,hObs,hDer,hLo⟩ :=
    B.actual_zero_depth_reflected_seam_observer_from_original_moving_center hr hj hX hJ hJJ hd hγ hγR hG
  have hProbe := B.actual_reflected_origin_nonzero_observation_supplies_strict_left_vertical_height_gap
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hγ g hExact hObs hLo
  obtain ⟨t,ht,_hX,_hL,hGap,_hPreGap⟩ := hProbe γ hγ
  let x : P := (-t,0)
  have hx : x.1<0 := neg_neg_of_pos ht.1
  obtain ⟨η,hη,hEarly⟩ := L.same_observed_height_gap_to_actual_seam_outward
    hr hα hX hJJ (native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict) x hx hGap
  have hPre : ∀ᶠ n in atTop,T n 0∈nativeRoundBoundary r ∧ η≤ν n ∧ η/(S.scale (m n))≤out n := by
    filter_upwards [hK.tendsto_atTop.eventually hEarly] with n hn
    have hB : T n 0∈nativeRoundBoundary r :=
      ((native_cayley_cartesian_bijective_boundary hr (S.scale_pos (m n)) _
        (native_cayley_radial_dir_unit (S.center (m n)))).mapsTo (show (0:P).1=0 from rfl)).1
    exact ⟨hB,hn⟩
  have hD := B.actual_same_reflected_subsequence_original_height_derivative_tendsto
    hr hX hJ hJJ hγR hG (0:P) hz hLeft
  have hCol : Continuous (fun H : P→L[ℝ]ℝ=>H domainS) :=
    (ContinuousLinearMap.apply ℝ ℝ domainS).continuous
  have hS : Tendsto ν atTop (𝓝 aS) := (hCol.tendsto _).comp hD
  have hSa : η≤aS := ge_of_tendsto hS (hPre.mono fun _ hn=>hn.2.1)
  have hMk : StrictMono m := fun _ _ h=>Nat.lt_of_add_lt_add_right (hOrig h)
  have hScale : Tendsto (fun n=>S.scale (m n)) atTop (𝓝 0) := S.scale_zero.comp hMk.tendsto_atTop
  have hOut : Tendsto out atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro x
    let c := max x 1
    have hc : 0<c := zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [hPre,hScale.eventually (Iio_mem_nhds (div_pos hη hc))] with n hn hSmall
    have hρ := S.scale_pos (m n)
    have hMul : S.scale (m n)*c≤η := (le_div_iff₀ hc).mp (show S.scale (m n)<η/c from hSmall).le
    have hLe : c≤η/(S.scale (m n)) := (le_div_iff₀ hρ).mpr (by simpa only [mul_comm] using hMul)
    exact (le_max_left x 1).trans (hLe.trans hn.2.2)
  have hGmap : MapsTo g Ω Q.source := fun z hz=>
    B.source_eq.symm ▸ closedBall_subset_ball B.δ_lt (hG.values_in_range (ball_subset_closedBall hz))
  have hCC : ContinuousOn B.originCoefficient Q.source :=
    B.source_eq.symm ▸ B.operator_smooth.continuousOn
  obtain ⟨_hu,ha,hCyl⟩ := actual_native_hofer_same_C1_limit_CR_through_real_seam α X hX J hJ
    (ι B.c) ι A B.c B.chart ⟨B.forward_smooth,hCC⟩ g isOpen_ball hG.c1 hGmap (fun z hz=>hCR z hz.1)
  have hCyl₀ := hCyl (0:P) ⟨hz,hLeft⟩
  have hTrace (z : P) (hz : z∈Ω) (h0 : z.1=0) : a z=A :=
    (congrArg Prod.fst (hExact ⟨ball_subset_closedBall hz,h0.le⟩)).trans (L.same_seam z h0).1
  have hU₀ : u 0=ι B.c :=
    (congrArg Prod.snd (hExact ⟨ball_subset_closedBall hz,hLeft⟩)).trans B.c_image.symm
  have hAD := ((ha (0:P) hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hAt := native_hofer_fixed_actual_seam_height_tangential_derivative_zero a A
    isOpen_ball (0:P) hz rfl hAD hTrace
  obtain ⟨_hNormal,hSigned,hSplit⟩ :=
    native_hofer_real_seam_CR_signed_contact_jet α X (J (u 0)) u a (0:P) hCyl₀ hAt
  exact ⟨R,hR,hRB,n₀,ψ,g,Dg,hG,hOrig,hNative,hExact,
    fun n=>L.selected_points_strict_and_exact (k n),hZ.1.comp hK.tendsto_atTop,hIn,
    hZ.2.comp hK.tendsto_atTop,hDer,hLo,fun ε hε=>by
      obtain ⟨t,ht,hx,hxD,hGap,e,he,hE⟩ := hProbe ε hε
      exact ⟨t,ht,hx,hxD,hGap,e,he,hK.tendsto_atTop.eventually hE⟩,
    hTrace 0 hz rfl,hU₀,hCyl₀,hAt,hη.trans_le hSa,hSigned,hSplit,hS,hOut,η,hη,hSa,hPre⟩

end NativeBishopActualRegularOriginWindow
namespace NativeBishopActualBoundedDepthCayleyC0
variable [T2Space M]

theorem actual_zero_depth_regular_filling_parameter_has_verified_original_seam
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (he : Module.finrank ℝ E=3) (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : L.d=0)
    {O : Set P} (hO : IsOpen O) (hK : IsCompact K) (hKO : K⊆O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hFill : InjOn ι K) (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (c : P) (hc : c∈K) (hEc : ι c=L.v 0)
    (hReg : c∈nativeCharacteristicRegularPatch α ι O) :
    (∀ n,L.trueOriginCayleyFilling n 0∈K) ∧
    Tendsto (fun n=>L.trueOriginCayleyFilling n 0) atTop (𝓝[K] c) ∧
    ∃ B : NativeBishopActualRegularOriginWindow L O,B.c=c ∧ B.VerifiedZeroDepthRegularOriginalSeam := by
  obtain ⟨hMem,c',_hc',_hEc',hUnique,hLim⟩ := L.actual_same_selected_fixed_seam_filling_parameter_tendsto
    hr hK (hι.continuousOn.mono hKO) hFill (0:P) rfl
  have heq : c=c' := hUnique c hc hEc
  rw [←heq] at hLim
  obtain ⟨B,hB⟩ := L.actual_true_regular_origin_window_of_same_filling_parameter
    he hr hj hEmb hInj hα hX hJ hJJ hJs hO hK hKO hι hFill hImm c hc hEc hReg
  exact ⟨hMem,hLim,B,hB,
    B.actual_zero_depth_regular_origin_seam_from_original_selection hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd⟩

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualRegularOriginWindow.actual_zero_depth_regular_origin_seam_from_original_selection
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_zero_depth_regular_filling_parameter_has_verified_original_seam
end CannasHarness.Smooth.Ch11HoferNativeBubble
