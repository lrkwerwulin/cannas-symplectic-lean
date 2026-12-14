import CannasHarness.Chapter11HoferNativeBishopActualReflectedHeightDerivative
import CannasHarness.Chapter11HoferNativeC1FixedHeightSeamJets

/-! The actual original positive scaled outward height bound survives
on the identical native C¹ extension at the real origin. It is
the positive tangential contact value there. The unscaled original
disk boundary slope diverges, with no claimed unscaled upper bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1430000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_same_positive_depth_native_reflected_origin_outward_slope
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d) :
    ∃ R>0, R<B.R ∧ ∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W) (Dg : P→P→L[ℝ]W),
      let γ := R/128
      let Q := B.originChart
      let a := fun z=>(Q (g z)).1
      let u := fun z=>(Q (g z)).2
      let k := fun n=>ψ n+n₀
      let m := fun n=>σ (L.τ (k n))
      let p := fun n=>nativeCayleyDiskChart r (S.scale (m n)) (nativeCayleyRadialDir (S.center (m n))) 0
      let aS := fderiv ℝ a (0:P) domainS
      let uT := mfderiv IP IE u (0:P) domainT
      let ν := fun n=>fderiv ℝ (fun w=>(L.trueOriginCayleyRows (k n) w).1) (0:P) domainS
      let out := fun n=>nativeHoferOriginalOutwardHeightJet r (F.height (m n+S.tail)) (p n)
      NativeHoferCRFixedWindowC1Limit (0:P) γ (closedBall (0:W) B.δ) B.speed.toNNReal
        (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg ∧
      StrictMono (fun n=>m n+S.tail) ∧
      ContMDiffOn IP IC 1 (fun z=>Q (g z)) (ball (0:P) γ) ∧
      EqOn (fun z=>Q (g z)) L.trueOriginCayleyLimit (closedBall (0:P) γ∩nativeBishopClosedCayleyLeft) ∧
      a 0=A ∧ u 0=ι B.c ∧ CylindricalCRAt α X (J (u 0)) u a (0:P) ∧
      fderiv ℝ a (0:P) domainT=0 ∧
      Form.eval₁ α (u 0) (mfderiv IP IE u (0:P) domainS)=0 ∧
      aS=Form.eval₁ α (u 0) uT ∧
      uT=aS • (show E from X.atPoint (u 0))+J (u 0) (mfderiv IP IE u (0:P) domainS) ∧
      Tendsto ν atTop (𝓝 aS) ∧ Tendsto out atTop atTop ∧
      ∃ η>0,η≤aS ∧ ∀ᶠ n in atTop,p n∈nativeRoundBoundary r ∧ η≤ν n ∧ η/(S.scale (m n))≤out n := by
  obtain ⟨R,hR,hRB,n₀,ψ,g,Dg,hG,hOrig,_hCoord,hNative,hExact,_hReal,hCR⟩ :=
    B.actual_same_native_origin_limit_has_C1_extension_via_true_reflection hr hX hJ hJJ
  let γ := R/128
  let Ω := ball (0:P) γ
  let Q := B.originChart
  let a := fun z=>(Q (g z)).1
  let u := fun z=>(Q (g z)).2
  let k := fun n=>ψ n+n₀
  let m := fun n=>σ (L.τ (k n))
  let p := fun n=>nativeCayleyDiskChart r (S.scale (m n)) (nativeCayleyRadialDir (S.center (m n))) 0
  let aS := fderiv ℝ a (0:P) domainS
  let ν := fun n=>fderiv ℝ (fun w=>(L.trueOriginCayleyRows (k n) w).1) (0:P) domainS
  let out := fun n=>nativeHoferOriginalOutwardHeightJet r (F.height (m n+S.tail)) (p n)
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hγR : γ≤B.R := by dsimp [γ]; linarith
  have hz : (0:P)∈Ω := mem_ball_self hγ
  have hLeft : ((0:P).1≤0) := le_rfl
  have hK : StrictMono k := fun _ _ h=>Nat.add_lt_add_right (hG.strict_subsequence h) _
  have hD := B.actual_same_reflected_subsequence_original_height_derivative_tendsto
    hr hX hJ hJJ hγR hG (0:P) hz hLeft
  have hCol : Continuous (fun D : P→L[ℝ]ℝ=>D domainS) :=
    (ContinuousLinearMap.apply ℝ ℝ domainS).continuous
  have hS : Tendsto ν atTop (𝓝 aS) := (hCol.tendsto _).comp hD
  obtain ⟨_,_,_,η,hη,hEarly⟩ := L.actual_bounded_Cayley_same_positive_depth_original_gap_and_seam_outward
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  have hPre : ∀ᶠ n in atTop,p n∈nativeRoundBoundary r ∧ η≤ν n ∧ η/(S.scale (m n))≤out n :=
    (hK.tendsto_atTop.eventually hEarly).mono (fun n hn=>hn.2)
  have hSa : η≤aS := ge_of_tendsto hS (hPre.mono (fun n hn=>hn.2.1))
  have hMk : StrictMono m := by
    intro i n hn
    exact Nat.lt_of_add_lt_add_right (hOrig hn)
  have hScale : Tendsto (fun n=>S.scale (m n)) atTop (𝓝 0) :=
    S.scale_zero.comp hMk.tendsto_atTop
  have hOut : Tendsto out atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro x
    let c := max x 1
    have hc : 0<c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hPre,hScale.eventually (Iio_mem_nhds (div_pos hη hc))] with n hn hSmall
    have hρ : 0<S.scale (m n) := S.scale_pos (m n)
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
  obtain ⟨hNormal,hSigned,hSplit⟩ := native_hofer_real_seam_CR_signed_contact_jet α X (J (u 0)) u a (0:P) hCyl₀ hAt
  exact ⟨R,hR,hRB,n₀,ψ,g,Dg,hG,hOrig,hNative,hExact,hTrace 0 hz rfl,hU₀,hCyl₀,
    hAt,hNormal,hSigned,hSplit,hS,hOut,η,hη,hSa,hPre⟩

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_native_reflected_origin_outward_slope
end CannasHarness.Smooth.Ch11HoferNativeBubble
