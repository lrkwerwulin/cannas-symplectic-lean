import CannasHarness.Chapter11HoferNativeBishopTrueObservedDepthHessian

/-! Use the actual observed oscillation on one fixed closed-left
compact window to select a permitted shrinking inward length. This
forces true Hessian blow-up without any presumed oscillation rate at
the selected center's own depth, or any smooth limit at the seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 32000000
set_option synthInstance.maxHeartbeats 1780000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "left" => nativeHoferCROpenLeft
local notation "closedLeft" => nativeBishopClosedCayleyLeft
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

def nativeBishopActualCayleyOscillationFrom (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (p : ℝ×V) (n : ℕ) : ℝ :=
  sSup ((fun z=>dist (L.actualMovingOriginalCayleyObservation n z) p) ''
    (closedBall (0:P) 1∩closedLeft))

def nativeBishopActualCayleyHessianInwardLength (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (p : ℝ×V) (n : ℕ) : ℝ :=
  256*(nativeBishopActualCayleyOscillationFrom L p n+1/(1+(n:ℝ)))

structure NativeBishopActualObservedHessianLayer
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (p : ℝ×V) where
  point : ℕ→P
  length_pos : ∀ n,0<nativeBishopActualCayleyHessianInwardLength L p n
  length_zero : Tendsto (nativeBishopActualCayleyHessianInwardLength L p) atTop (𝓝 0)
  point_strict : ∀ n,point n∈left
  point_zero : Tendsto point atTop (𝓝 (0:P))
  layer_estimate : ∀ᶠ n in atTop,
    let ℓ := L.actualOriginalCayleyAxisDepth n
    let h := nativeBishopActualCayleyHessianInwardLength L p n
    point n∈ball (L.actualMovingOriginalCayleyPoint n) h ∧
      ℓ≤ -(point n).1 ∧ -(point n).1≤ℓ+h ∧
      (1/64:ℝ)/h<‖iteratedFDeriv ℝ 2 (L.actualMovingOriginalCayleyObservation n) (point n)‖
  actual_Hessian_unbounded : Tendsto
    (fun n=>‖iteratedFDeriv ℝ 2 (L.actualMovingOriginalCayleyObservation n) (point n)‖)
    atTop atTop

namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_constant_observation_same_rows_have_true_shrinking_Hessian_layer
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hd : L.d=0)
    (p : ℝ×V) (hConst : ∀ z∈closedLeft,L.g z=p) :
    Nonempty (NativeBishopActualObservedHessianLayer L p) := by
  classical
  let W := closedBall (0:P) 1∩closedLeft
  let ε := nativeBishopActualCayleyOscillationFrom L p
  let h := nativeBishopActualCayleyHessianInwardLength L p
  let Z := L.actualMovingOriginalCayleyPoint
  let o := L.actualMovingOriginalCayleyObservation
  have hZeroW : (0:P)∈W := ⟨mem_closedBall_self zero_le_one,by
    change (0:ℝ)≤0
    exact le_rfl⟩
  have hWC : IsCompact W := (isCompact_closedBall (0:P) 1).inter_right
    (show IsClosed {z : P|z.1≤0} from isClosed_le continuous_fst continuous_const)
  have hBd (n : ℕ) : BddAbove ((fun z=>dist (o n z) p) '' W) := by
    have hC : ContinuousOn (fun z=>dist (o n z) p) W := by
      intro z hz
      have hAt : ContinuousAt (fun w : P=>dist (o n w) p) z :=
        (L.actual_original_observed_row_smooth_at_every_closed_left_point hr hj n z hz.2).continuousAt.dist
          (continuousAt_const : ContinuousAt (fun _ : P=>p) z)
      exact hAt.continuousWithinAt
    exact (hWC.image_of_continuousOn hC).bddAbove
  have hεB (n : ℕ) (z : P) (hz : z∈W) : dist (o n z) p≤ε n :=
    le_csSup (hBd n) ⟨z,hz,rfl⟩
  have hε₀ (n : ℕ) : 0≤ε n := dist_nonneg.trans (hεB n 0 hZeroW)
  have hUniform (η : ℝ) (hη : 0<η) :
      ∀ᶠ n in atTop,∀ z∈W,dist (o n z) p<η := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (L.value_tend 1)) η hη] with n hn
    intro z hz
    have h0 := hn z hz
    rw [hConst z hz.2,dist_comm] at h0
    exact h0
  have hεT : Tendsto ε atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro a ha
    filter_upwards [hUniform (a/2) (half_pos ha)] with n hn
    have hεSmall : ε n≤a/2 := by
      change sSup ((fun z=>dist (o n z) p) '' W)≤a/2
      have hNon : ((fun z=>dist (o n z) p) '' W).Nonempty :=
        ⟨dist (o n 0) p,⟨0,hZeroW,rfl⟩⟩
      refine csSup_le hNon ?_
      rintro d ⟨z,hz,rfl⟩
      exact (hn z hz).le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hε₀ n)]
    exact hεSmall.trans_lt (half_lt_self ha)
  have hh₀ (n : ℕ) : 0<h n := by
    change 0<256*(ε n+1/(1+(n:ℝ)))
    have hn : 0<1/(1+(n:ℝ)) := by positivity
    exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (hε₀ n) hn)
  have hhT : Tendsto h atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ=>1/(1+(n:ℝ))) atTop (𝓝 0) := by
      simpa only [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
    change Tendsto (fun n : ℕ=>256*(ε n+1/(1+(n:ℝ)))) atTop (𝓝 0)
    simpa only [add_zero,mul_zero] using (hεT.add hN).const_mul (256:ℝ)
  have hZT := (L.actual_zero_depth_moving_original_center_converges_to_seam_and_height hd).1
  have hsmallT : Tendsto (fun n=>‖Z n‖+h n) atTop (𝓝 0) := by
    simpa only [Z,norm_zero,add_zero] using hZT.norm.add hhT
  have hsmall : ∀ᶠ n in atTop,‖Z n‖+h n<1 :=
    hsmallT.eventually (Iio_mem_nhds zero_lt_one)
  let good := fun (n : ℕ) (w : P)=>
    w∈ball (Z n) (h n) ∧ w∈left ∧ L.actualOriginalCayleyAxisDepth n≤ -w.1 ∧
      -w.1≤L.actualOriginalCayleyAxisDepth n+h n ∧
      (1/64:ℝ)/h n<‖iteratedFDeriv ℝ 2 (o n) w‖
  have hGood : ∀ᶠ n in atTop, ∃ w,good n w := by
    filter_upwards [hsmall] with n hn
    obtain ⟨v,_,_,hv⟩ := L.actual_original_sliding_observation_gain_or_true_Hessian_inward hr hj n
    obtain ⟨hGeo,hAlt⟩ := hv (h n) (hh₀ n)
    have hWin (t : ℝ) (ht : t∈Icc (0:ℝ) (h n)) : Z n+t • v∈W := by
      obtain ⟨hL,_,_,hDist⟩ := hGeo t ht
      refine ⟨mem_closedBall.mpr ?_,(show (Z n+t • v).1<0 from hL).le⟩
      calc
        dist (Z n+t • v) (0:P)≤dist (Z n+t • v) (Z n)+dist (Z n) 0 := dist_triangle _ _ _
        _=t+‖Z n‖ := by rw [hDist,dist_zero_right]
        _≤1 := by linarith only [hn,ht.2]
    rcases hAlt with hAmp|⟨t,ht,hH⟩
    · have hStart : Z n∈W := by
        simpa only [zero_smul,add_zero] using hWin 0 (left_mem_Icc.mpr (hh₀ n).le)
      have hEnd : Z n+h n • v∈W := hWin (h n) (right_mem_Icc.mpr (hh₀ n).le)
      have hUpper : ‖o n (Z n+h n • v)-o n (Z n)‖≤2*ε n := by
        rw [← dist_eq_norm]
        calc
          _≤dist (o n (Z n+h n • v)) p+dist p (o n (Z n)) := dist_triangle _ _ _
          _≤_ := by
            rw [dist_comm p (o n (Z n)),two_mul]
            exact add_le_add (hεB n _ hEnd) (hεB n _ hStart)
      have hNum : 0<1/(1+(n:ℝ)) := by positivity
      change (1/64:ℝ)*(256*(ε n+1/(1+(n:ℝ))))<
        ‖o n (Z n+h n • v)-o n (Z n)‖ at hAmp
      linarith only [hAmp,hUpper,hε₀ n,hNum]
    · obtain ⟨hL,hLow,hHigh,hDist⟩ := hGeo t (Ico_subset_Icc_self ht)
      exact ⟨Z n+t • v,mem_ball.mpr (hDist.trans_lt ht.2),hL,hLow,hHigh,hH⟩
  let q : ℕ→P := fun n=>if g : ∃ w,good n w then g.choose else Z n
  have hq (n : ℕ) (e : ∃ w,good n w) : good n (q n) := by
    simpa only [q,dif_pos e] using e.choose_spec
  have hqE : ∀ᶠ n in atTop,good n (q n) := hGood.mono hq
  have hqL (n : ℕ) : q n∈left := by
    by_cases hg : ∃ w,good n w
    · exact (hq n hg).2.1
    · simpa only [q,dif_neg hg] using (L.actual_unscaled_moving_center_observation_jet_lower hr hj n).1
  have hqT : Tendsto q atTop (𝓝 (0:P)) := by
    apply Metric.tendsto_nhds.mpr
    intro a ha
    filter_upwards [hqE,hsmallT.eventually (Iio_mem_nhds ha)] with n hn e
    calc
      dist (q n) 0≤dist (q n) (Z n)+dist (Z n) 0 := dist_triangle _ _ _
      _<a := by
        rw [dist_zero_right]
        have hD := mem_ball.mp hn.1
        linarith only [hD,e]
  have hhPosT : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hhT,Eventually.of_forall hh₀⟩
  have hhI : Tendsto (fun n=>(h n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hhPosT
  have hCoef : Tendsto (fun n=>(1/64:ℝ)/h n) atTop atTop := by
    simpa only [div_eq_mul_inv] using hhI.const_mul_atTop (show 0<(1/64:ℝ) by norm_num)
  have hHuge : Tendsto (fun n=>‖iteratedFDeriv ℝ 2 (o n) (q n)‖) atTop atTop :=
    tendsto_atTop_mono' atTop (hqE.mono (fun _ hn=>hn.2.2.2.2.le)) hCoef
  exact ⟨⟨q,hh₀,hhT,hqL,hqT,hqE.mono (fun _ hG=>⟨hG.1,hG.2.2⟩),hHuge⟩⟩

variable [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V] [T2Space M] [CompactSpace M]

theorem actual_zero_depth_singular_same_original_observed_Hessian_becomes_unbounded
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
    Nonempty (NativeBishopActualObservedHessianLayer L (A,j (ι c))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hC,_,_,_,_,_,_⟩ :=
    L.actual_singular_zero_depth_same_native_limit_and_original_observed_layer hr hj hEmb hInj hα hX
      hJ hJJ hJs hStrict hd hO hK hKO hι hFill hImm c hc hEc hSing
  exact L.actual_constant_observation_same_rows_have_true_shrinking_Hessian_layer hr hj hd
    (A,j (ι c)) (fun z hz=>(hC z hz).1)

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_constant_observation_same_rows_have_true_shrinking_Hessian_layer
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_zero_depth_singular_same_original_observed_Hessian_becomes_unbounded
end CannasHarness.Smooth.Ch11HoferNativeBubble
