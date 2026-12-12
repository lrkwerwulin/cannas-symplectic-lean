import CannasHarness.Chapter11HoferNativeReflectedCRActualMixedNormalThird

/-! One true local mollification of a continuous jet converges
uniformly on the compact smaller ball. The same radius and genuine
mass-one kernels as for the weak derivative approximants are used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 980000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Convolution
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_closed_ball_continuous_memLp_two
    (p : P) (ε : ℝ) (q : P→W) (hq : ContinuousOn q (closedBall p ε)) :
    MemLp q 2 (Measure.restrict ν (ball p ε)) := by
  let μ := Measure.restrict ν (ball p ε)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  obtain ⟨L,hL⟩ := (isCompact_closedBall p ε).exists_bound_of_continuousOn (f:=q) hq
  apply MemLp.of_bound ((hq.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) L
  filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=ε))] with z hz
  exact hL z (ball_subset_closedBall hz)

theorem native_hofer_CR_true_interior_mollification_uniform
    (η : NativeHoferCRMollifierSequence) (p : P) (ε γ : ℝ) (hγ : 0<γ) (hγε : γ<ε)
    (q : P→W) (hq : ContinuousOn q (closedBall p ε)) :
    ∃ D : ℕ→ℝ,(∀ n,0≤D n) ∧ Tendsto D atTop (𝓝 0) ∧
      ∀ n,∀ z∈closedBall p γ,‖nativeHoferCRLocalSmoothKernel p ε q (η.kernel n) z-q z‖≤D n := by
  let g := fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)
  let T := closedBall p γ
  let F := fun n z=>‖g n z-q z‖
  let D := fun n=>sSup (F n '' T)
  have hi := native_hofer_CR_closed_ball_continuous_memLp_two p ε q hq
  have hQ : AEStronglyMeasurable ((ball p ε).indicator q) ν :=
    (native_hofer_CR_kernel_zero_extension_L2_and_L1 p ε q hi).1.aestronglyMeasurable
  have hG (n : ℕ) : Continuous (g n) :=
    (native_hofer_CR_kernel_smooth_of_L2 p ε q hi (η.kernel n) (η.smooth n)
      ((isCompact_closedBall (0:P) (η.radius n)).of_isClosed_subset (isClosed_tsupport _)
        ((η.support_bound n).trans ball_subset_closedBall))).continuous
  have hTop (n : ℕ) : BddAbove (F n '' T) :=
    (isCompact_closedBall p γ).bddAbove_image
      (((hG n).continuousOn.sub (hq.mono (closedBall_subset_closedBall hγε.le))).norm)
  have hPoint (n : ℕ) (z : P) (hz : z∈T) : F n z≤D n := le_csSup (hTop n) (mem_image_of_mem _ hz)
  have hp : p∈T := mem_closedBall_self hγ.le
  have hD₀ (n : ℕ) : 0≤D n := (norm_nonneg _).trans (hPoint n p hp)
  refine ⟨D,hD₀,?_ ,hPoint⟩
  refine tendsto_order.mpr ⟨fun b hb=>Eventually.of_forall (fun n=>hb.trans_le (hD₀ n)),?_⟩
  intro b hb
  have hUC := (isCompact_closedBall p ε).uniformContinuousOn_of_continuous hq
  obtain ⟨δ,hδ,hCont⟩ := Metric.uniformContinuousOn_iff.mp hUC (b/2) (half_pos hb)
  have hr := (tendsto_order.mp η.radius_decay).2 (min δ (ε-γ)) (lt_min hδ (sub_pos.mpr hγε))
  filter_upwards [hr] with n hn
  have hr₁ : η.radius n<δ := hn.trans_le (min_le_left ..)
  have hr₂ : η.radius n<ε-γ := hn.trans_le (min_le_right ..)
  have hc (z : P) (hz : z∈T) : F n z≤b/2 := by
    have hZ := mem_closedBall.mp hz
    have hz' : z∈closedBall p ε := closedBall_subset_closedBall hγε.le hz
    change dist (g n z) (q z)≤b/2
    have hl := MeasureTheory.dist_convolution_le (μ:=ν) (x₀:=z) (R:=η.radius n) (z₀:=q z)
      (half_pos hb).le ((subset_tsupport (η.kernel n)).trans (η.support_bound n)) (η.nonneg n) (η.unit_integral n) hQ ?_
    · change dist (nativeHoferCRLocalSmoothKernel p ε q (η.kernel n) z) (q z)≤b/2
      rw [nativeHoferCRLocalSmoothKernel,nativeHoferCRKernelApplyRight,convolution_flip]
      exact hl
    · intro y hy
      have hyb : y∈ball p ε := by
        apply mem_ball.mpr
        exact (dist_triangle y z p).trans_lt (by linarith [mem_ball.mp hy])
      rw [indicator_of_mem hyb]
      exact (hCont y (ball_subset_closedBall hyb) z hz' ((mem_ball.mp hy).trans hr₁)).le
  have hNT : (F n '' T).Nonempty := ⟨F n p,mem_image_of_mem _ hp⟩
  have hNd : D n≤b/2 := by
    apply csSup_le hNT
    rintro y ⟨z,hz,hzy⟩
    rw [←hzy]
    exact hc z hz
  exact hNd.trans_lt (half_lt_self hb)

#print axioms native_hofer_CR_closed_ball_continuous_memLp_two
#print axioms native_hofer_CR_true_interior_mollification_uniform
end CannasHarness.Smooth.Ch11HoferNativeBoundary
