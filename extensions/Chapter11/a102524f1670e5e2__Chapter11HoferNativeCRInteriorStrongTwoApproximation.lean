import CannasHarness.Chapter11HoferNativeCRSameSmoothedMapTwoDerivatives

/-! Strong convergence on one true smaller ball for the value
and all the actual classical partials of one common smoothed map. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 835000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def NativeHoferCRLocalStrongL2 (S : Set P) (g : ℕ→P→W) (q : P→W) : Prop :=
  (∀ n,MemLp (g n-q) 2 (Measure.restrict ν S)) ∧
    Tendsto (fun n=>∫ x in S,‖g n x-q x‖^2 ∂ν) atTop (𝓝 0)

theorem native_hofer_CR_local_strong_L2_eventual_congr
    (S : Set P) (hS : MeasurableSet S) (g d : ℕ→P→W) (q : P→W)
    (hg : NativeHoferCRLocalStrongL2 S g q)
    (hd : ∀ n,MemLp (d n-q) 2 (Measure.restrict ν S))
    (hE : ∀ᶠ n in atTop,EqOn (d n) (g n) S) :
    NativeHoferCRLocalStrongL2 S d q := by
  refine ⟨hd,hg.2.congr' ?_⟩
  filter_upwards [hE] with n hn
  apply setIntegral_congr_fun hS
  intro x hx
  exact congrArg (fun y : W=>‖y-q x‖^2) (hn hx).symm

theorem native_hofer_CR_continuous_map_memLp_two_on_ball
    (q : P→W) (hq : Continuous q) (p : P) (δ : ℝ) :
    MemLp q 2 (Measure.restrict ν (ball p δ)) := by
  let μ := Measure.restrict ν (ball p δ)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=δ)).ne
  obtain ⟨M,hM⟩ := (isCompact_closedBall p δ).exists_bound_of_continuousOn hq.continuousOn
  apply MemLp.of_bound (hq.aestronglyMeasurable (μ:=μ)) M
  filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=δ))] with x hx
  exact hM x (ball_subset_closedBall hx)

theorem native_hofer_CR_restricted_kernel_strong_L2_on_subball
    (U : NativeHoferCRMollifierSequence) (p : P) (ε δ : ℝ) (hδε : δ≤ε)
    (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p ε))) :
    NativeHoferCRLocalStrongL2 (ball p δ) (fun n=>nativeHoferCRLocalSmoothKernel p ε q (U.kernel n)) q := by
  let S := ball p δ
  let d := fun n=>nativeHoferCRLocalSmoothKernel p ε q (U.kernel n)
  let e := fun n x=>d n x-(ball p ε).indicator q x
  have hE : (∀ n,MemLp (e n) 2 ν) ∧ Tendsto (fun n=>∫ x,‖e n x‖^2 ∂ν) atTop (𝓝 0) :=
    actual_native_hofer_CR_local_kernel_strong_L2_approximation U p ε q hq
  have hEq (n : ℕ) : EqOn (e n) (d n-q) S := by
    intro x hx
    change d n x-(ball p ε).indicator q x=d n x-q x
    rw [indicator_of_mem (ball_subset_ball hδε hx)]
  refine ⟨fun n=>?_,?_⟩
  · have hR : MemLp (e n) 2 (Measure.restrict ν S) :=
      (hE.1 n).mono_measure (Measure.restrict_le_self (μ:=ν) (s:=S))
    have hAE : e n=ᵐ[Measure.restrict ν S]d n-q := by
      filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=δ))] with x hx
      exact hEq n hx
    exact (memLp_congr_ae hAE).mp hR
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE.2 (fun _=>?_ ) (fun n=>?_ )
    · exact integral_nonneg (fun _=>sq_nonneg _)
    · calc
        _=∫ x in S,‖e n x‖^2 ∂ν := by
          apply setIntegral_congr_fun measurableSet_ball
          intro x hx
          exact congrArg (fun z : W=>‖z‖^2) (hEq n hx).symm
        _≤_ := setIntegral_le_integral
          (MemLp.integrable_norm_pow (p:=2) (hE.1 n) (by decide)) (ae_of_all _ (fun _=>sq_nonneg _))

/-- The f, Q and H approximants here are one map and its actual
classical derivatives, not independently chosen sequences. -/
structure NativeHoferCRSameSmoothedMapStrongTwo
    (U : NativeHoferCRMollifierSequence) (p : P) (ε δ : ℝ)
    (f : P→W) (H : Fin 2→Fin 2→P→W) : Prop where
  smooth : ∀ n,ContDiff ℝ ∞ (nativeHoferCRLocalSmoothKernel p ε f (U.kernel n))
  matching : ∀ᶠ n in atTop,
    let u := nativeHoferCRLocalSmoothKernel p ε f (U.kernel n)
    (∀ i,EqOn (nativeHoferCRWeakFirst u i)
      (nativeHoferCRLocalSmoothKernel p ε (nativeHoferCRWeakFirst f i) (U.kernel n)) (ball p δ)) ∧
    (∀ i j,EqOn (nativeHoferCRClassicalSecond u i j)
      (nativeHoferCRLocalSmoothKernel p ε (H i j) (U.kernel n)) (ball p δ))
  value_strong : NativeHoferCRLocalStrongL2 (ball p δ)
    (fun n=>nativeHoferCRLocalSmoothKernel p ε f (U.kernel n)) f
  first_strong : ∀ i,NativeHoferCRLocalStrongL2 (ball p δ)
    (fun n=>nativeHoferCRWeakFirst (nativeHoferCRLocalSmoothKernel p ε f (U.kernel n)) i)
    (nativeHoferCRWeakFirst f i)
  second_strong : ∀ i j,NativeHoferCRLocalStrongL2 (ball p δ)
    (fun n=>nativeHoferCRClassicalSecond (nativeHoferCRLocalSmoothKernel p ε f (U.kernel n)) i j) (H i j)

theorem native_hofer_CR_same_smoothed_map_strong_two
    (U : NativeHoferCRMollifierSequence) (p : P) (ε δ : ℝ) (hδε : δ<ε)
    (f : P→W) (H : Fin 2→Fin 2→P→W) :
    let μ := Measure.restrict ν (ball p ε)
    let Q := nativeHoferCRWeakFirst f
    MemLp f 2 μ→(∀ i,MemLp (Q i) 2 μ)→(∀ i j,MemLp (H i j) 2 μ)→
    (∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ f (Q i) φ (nativeHoferCRWeakAxis i))→
    (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j))→
    NativeHoferCRSameSmoothedMapStrongTwo U p ε δ f H := by
  dsimp only
  intro hf hQ hH h1 h2
  let u := fun n=>nativeHoferCRLocalSmoothKernel p ε f (U.kernel n)
  let Q := nativeHoferCRWeakFirst f
  have hS (n : ℕ) : tsupport (U.kernel n)⊆closedBall (0:P) (U.radius n) :=
    (U.support_bound n).trans ball_subset_closedBall
  have hC (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    native_hofer_CR_kernel_smooth_of_L2 p ε f hf (U.kernel n) (U.smooth n)
      ((isCompact_closedBall (0:P) (U.radius n)).of_isClosed_subset (isClosed_tsupport _) (hS n))
  have hJ (n : ℕ) (i : Fin 2) : ContDiff ℝ ∞ (nativeHoferCRWeakFirst (u n) i) :=
    native_hofer_CR_smooth_actual_partial (u n) (hC n) i
  have hK (n : ℕ) (i j : Fin 2) :
      Continuous (nativeHoferCRClassicalSecond (u n) i j) :=
    (native_hofer_CR_smooth_actual_partial (nativeHoferCRWeakFirst (u n) i) (hJ n i) j).continuous
  have hR : ∀ᶠ n in atTop,U.radius n<ε-δ :=
    (tendsto_order.mp U.radius_decay).2 _ (sub_pos.mpr hδε)
  have hMatch : ∀ᶠ n in atTop,
      (∀ i,EqOn (nativeHoferCRWeakFirst (u n) i) (nativeHoferCRLocalSmoothKernel p ε (Q i) (U.kernel n)) (ball p δ)) ∧
      (∀ i j,EqOn (nativeHoferCRClassicalSecond (u n) i j)
        (nativeHoferCRLocalSmoothKernel p ε (H i j) (U.kernel n)) (ball p δ)) := by
    filter_upwards [hR] with n hn
    exact native_hofer_CR_convolution_same_map_buffered_two_derivatives p ε δ f H (U.kernel n) (U.radius n)
      (by linarith) ((U.smooth n).of_le (by simp)) (hS n) hf hQ h1 h2
  have hRestrict : Measure.restrict ν (ball p δ)≤Measure.restrict ν (ball p ε) :=
    Measure.restrict_mono_set ν (ball_subset_ball hδε.le)
  refine ⟨hC,hMatch,native_hofer_CR_restricted_kernel_strong_L2_on_subball U p ε δ hδε.le f hf,?_,?_⟩
  · intro i
    exact native_hofer_CR_local_strong_L2_eventual_congr (ball p δ) measurableSet_ball
      _ _ (Q i) (native_hofer_CR_restricted_kernel_strong_L2_on_subball U p ε δ hδε.le _ (hQ i))
      (fun n=>(native_hofer_CR_continuous_map_memLp_two_on_ball _ (hJ n i).continuous p δ).sub
        ((hQ i).mono_measure hRestrict)) (hMatch.mono (fun _ hn=>hn.1 i))
  · intro i j
    exact native_hofer_CR_local_strong_L2_eventual_congr (ball p δ) measurableSet_ball
      _ _ (H i j) (native_hofer_CR_restricted_kernel_strong_L2_on_subball U p ε δ hδε.le _ (hH i j))
      (fun n=>(native_hofer_CR_continuous_map_memLp_two_on_ball _ (hK n i j) p δ).sub
        ((hH i j).mono_measure hRestrict)) (hMatch.mono (fun _ hn=>hn.2 i j))

#print axioms native_hofer_CR_restricted_kernel_strong_L2_on_subball
#print axioms native_hofer_CR_same_smoothed_map_strong_two
end CannasHarness.Smooth.Ch11HoferNativeBoundary
