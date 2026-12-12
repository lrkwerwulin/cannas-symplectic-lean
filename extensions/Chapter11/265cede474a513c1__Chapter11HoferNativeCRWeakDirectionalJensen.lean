import CannasHarness.Chapter11HoferNativeCRSmoothSegmentJensen

/-! Pass the true smooth segment estimate to the original weak derivative,
using a fixed buffered ball and the same interior convolution. The step is
kept fixed during approximation; the resulting bound has no step loss. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩

theorem native_hofer_CR_strong_L2_squared_norm_integral_tendsto
    (S : Set P) (g : ℕ→P→W) (q : P→W)
    (hs : NativeHoferCRLocalStrongL2 S g q) (hq : MemLp q 2 (Measure.restrict ν S)) :
    Tendsto (fun n=>∫ x in S,‖g n x‖^2 ∂ν) atTop
      (𝓝 (∫ x in S,‖q x‖^2 ∂ν)) := by
  let μ := Measure.restrict ν S
  let hm := native_hofer_CR_local_L2_approx_memLp S g q hs hq
  have h := (native_hofer_CR_local_strong_to_stock_L2 S g q hs hq).norm.pow 2
  have eq (u : P→W) (hu : MemLp u 2 μ) : ‖hu.toLp u‖^2=∫ x,‖u x‖^2 ∂μ := by
    rw [native_hofer_CR_vector_Lp_two_norm_toLp,Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]
  rw [eq q hq] at h
  exact h.congr (fun n=>(eq (g n) (hm n)))

theorem native_hofer_CR_local_strong_L2_fixed_difference
    (S T : Set P) (g : ℕ→P→W) (q : P→W)
    (hST : S⊆T) (e : P) (h : ℝ) (hST' : (fun z : P=>z+h • e) '' S⊆T)
    (hG : NativeHoferCRLocalStrongL2 T g q) :
    NativeHoferCRLocalStrongL2 S (fun n=>nativeHoferCRVectorDifference (g n) e h)
      (nativeHoferCRVectorDifference q e h) := by
  have eq (n : ℕ) :
      nativeHoferCRVectorDifference (g n-q) e h =
        nativeHoferCRVectorDifference (g n) e h-nativeHoferCRVectorDifference q e h := by
    funext x
    change h⁻¹ • ((g n (x+h • e)-q (x+h • e))-(g n x-q x))=
      h⁻¹ • (g n (x+h • e)-g n x)-h⁻¹ • (q (x+h • e)-q x)
    rw [←smul_sub]
    congr 1
    abel
  refine ⟨fun n=>?_,?_⟩
  · rw [←eq n]
    exact native_hofer_CR_vector_difference_memLp_two e h hST hST' _ (hG.1 n)
  · have ht := hG.2.const_mul (4*‖h⁻¹‖^2)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _=>integral_nonneg (fun _=>sq_nonneg _)) (fun n=>?_ )
    have hi := native_hofer_CR_finite_difference_square_data_bound e h hST hST' _ (hG.1 n)
    rw [eq n] at hi
    exact hi

theorem native_hofer_CR_weak_directional_segment_Jensen
    (p : P) (ε δ σ : ℝ) (e : P) (h : ℝ) (hh : h≠0)
    (hbuf : δ+‖h • e‖<σ) (hσε : σ<ε)
    (q H : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p ε)))
    (hH : MemLp H 2 (Measure.restrict ν (ball p ε)))
    (hWeak : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) q H φ e) :
    MemLp (nativeHoferCRVectorDifference q e h) 2 (Measure.restrict ν (ball p δ)) ∧
    (∫ z in ball p δ,‖nativeHoferCRVectorDifference q e h z‖^2 ∂ν)≤
      ∫ z in ball p σ,‖H z‖^2 ∂ν := by
  obtain ⟨η⟩ := native_hofer_CR_exists_actual_concentrating_unit_kernels
  let S := ball p δ
  let T := ball p σ
  let g := fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)
  let d := fun n z=>fderiv ℝ (g n) z e
  have hcs (n : ℕ) : HasCompactSupport (η.kernel n) :=
    (isCompact_closedBall (0:P) (η.radius n)).of_isClosed_subset (isClosed_tsupport _)
      ((η.support_bound n).trans ball_subset_closedBall)
  have hG (n : ℕ) : ContDiff ℝ 1 (g n) :=
    (native_hofer_CR_kernel_smooth_of_L2 p ε q hq (η.kernel n) (η.smooth n) (hcs n)).of_le (by simp)
  have hD (n : ℕ) : Continuous (d n) := ((hG n).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hT : Measure.restrict ν T≤Measure.restrict ν (ball p ε) :=
    Measure.restrict_mono_set ν (ball_subset_ball hσε.le)
  have hg : NativeHoferCRLocalStrongL2 T g q :=
    native_hofer_CR_restricted_kernel_strong_L2_on_subball η p ε σ hσε.le q hq
  have hd : NativeHoferCRLocalStrongL2 T d H := by
    refine native_hofer_CR_local_strong_L2_eventual_congr T measurableSet_ball _ d H
      (native_hofer_CR_restricted_kernel_strong_L2_on_subball η p ε σ hσε.le H hH)
      (fun n=>(native_hofer_CR_continuous_map_memLp_two_on_ball _ (hD n) p σ).sub (hH.mono_measure hT)) ?_
    have hr := (tendsto_order.mp η.radius_decay).2 _ (sub_pos.mpr hσε)
    filter_upwards [hr] with n hn
    intro z hz
    exact native_hofer_CR_interior_weak_kernel_derivative p ε q H hq e hWeak (η.kernel n)
      ((η.smooth n).of_le (by simp)) (η.radius n)
      ((η.support_bound n).trans ball_subset_closedBall) z (by linarith [mem_ball.mp hz])
  obtain ⟨hst,hsh⟩ := native_hofer_CR_fixed_inner_ball_shift_subset p (h • e) σ δ hbuf
  have hg' := native_hofer_CR_local_strong_L2_fixed_difference S T g q hst e h hsh hg
  have hq' := native_hofer_CR_vector_difference_memLp_two e h hst hsh q (hq.mono_measure hT)
  refine ⟨hq',?_⟩
  exact le_of_tendsto_of_tendsto
    (native_hofer_CR_strong_L2_squared_norm_integral_tendsto S _ _ hg' hq')
    (native_hofer_CR_strong_L2_squared_norm_integral_tendsto T d H hd (hH.mono_measure hT))
    (Eventually.of_forall fun n=>native_hofer_CR_smooth_segment_Jensen_actual_L2 (g n) (hG n) e h hh p δ σ hbuf)

#print axioms native_hofer_CR_strong_L2_squared_norm_integral_tendsto
#print axioms native_hofer_CR_local_strong_L2_fixed_difference
#print axioms native_hofer_CR_weak_directional_segment_Jensen
end CannasHarness.Smooth.Ch11HoferNativeBoundary
