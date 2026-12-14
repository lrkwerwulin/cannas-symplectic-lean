import CannasHarness.Chapter11HoferNativeBishopSameAffineDerivativeHolder
import CannasHarness.Chapter11HoferNativeCRFixedWindowActualC1Ascoli

/-! Extract actual derivatives of the same closed-window family.
The values already have a specified uniform C0 limit, and it is
this exact function whose real derivative the operator limit is. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15200000
set_option synthInstance.maxHeartbeats 1060000
noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local notation "L" => P→L[ℝ]F

structure NativeBishopActualInteriorChartC1
    (p : P) (γ : ℝ) (f : ℕ→P→F) (g : P→F) (φ : ℕ→ℕ) (D : P→L) : Prop where
  strict_subsequence : StrictMono φ
  actual_value_limit : TendstoUniformlyOn (fun n=>f (φ n)) g atTop (closedBall p γ)
  actual_operator_limit : TendstoUniformlyOn (fun n=>fderiv ℝ (f (φ n))) D atTop (closedBall p γ)
  operator_continuous : ContinuousOn D (closedBall p γ)
  actual_derivative : ∀ z∈ball p γ,HasFDerivAt g (D z) z
  limit_C1 : ContDiffOn ℝ 1 g (ball p γ)

theorem native_bishop_CR_fixed_window_C1_of_actual_operator_modulus
    (p : P) (γ : ℝ) (f : ℕ→P→F) (g : P→F) (G B : ℝ)
    (hC0 : TendstoUniformlyOn f g atTop (closedBall p γ))
    (hLate : ∀ᶠ n in atTop,
      ContinuousOn (fderiv ℝ (f n)) (closedBall p γ) ∧
      (∀ z∈closedBall p γ,DifferentiableAt ℝ (f n) z ∧ ‖fderiv ℝ (f n) z‖≤G) ∧
      (∀ z w : P,z∈closedBall p γ→w∈closedBall p γ→
        ‖fderiv ℝ (f n) z-fderiv ℝ (f n) w‖≤B*Real.sqrt (dist z w))) :
    ∃ (φ : ℕ→ℕ) (D : P→L),NativeBishopActualInteriorChartC1 p γ f g φ D := by
  classical
  let S := closedBall p γ
  obtain ⟨N,hN⟩ := eventually_atTop.1 hLate
  let V : ℕ→S→L := fun n z=>fderiv ℝ (f (n+N)) z
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall p γ)
  have hAfter (n : ℕ) : N≤n+N := by omega
  have hC (n : ℕ) : Continuous (V n) :=
    continuousOn_iff_continuous_restrict.mp (hN _ (hAfter n)).1
  have hRange (n : ℕ) (z : S) : V n z∈closedBall (0:L) G :=
    mem_closedBall_zero_iff.mpr ((hN _ (hAfter n)).2.1 _ z.property).2
  have h0 : Tendsto (fun t : ℝ=>B*Real.sqrt t) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ=>B*Real.sqrt t) := continuous_const.mul Real.continuous_sqrt
    simpa only [Real.sqrt_zero,mul_zero] using (hc.continuousAt (x:=0)).tendsto
  have hEq : Equicontinuous V := Metric.equicontinuous_of_continuity_modulus _ h0 V (by
    intro z w n
    change dist (fderiv ℝ (f (n+N)) (z:P)) (fderiv ℝ (f (n+N)) (w:P))≤B*Real.sqrt (dist (z:P) (w:P))
    rw [dist_eq_norm (fderiv ℝ (f (n+N)) (z:P))]
    exact (hN _ (hAfter n)).2.2 z w z.property w.property)
  obtain ⟨τ,V₀,hτ,_hV₀,hUni⟩ := Ch11HoferNativeAscoli.actual_metric_slice_ascoli_subsequence
    V hC (closedBall (0:L) G) (isCompact_closedBall _ _) hRange hEq
  let φ := fun n=>τ n+N
  have hφ : StrictMono φ := fun i j hij=>Nat.add_lt_add_right (hτ hij) N
  let D : P→L := fun y=>if hy : y∈S then V₀ ⟨y,hy⟩ else 0
  have hSame (y : S) : D y=V₀ y := dif_pos y.property
  have hDC : ContinuousOn D S := continuousOn_iff_continuous_restrict.mpr
    (V₀.continuous.congr (fun y=>(hSame y).symm))
  have hDU : TendstoUniformlyOn (fun n=>fderiv ℝ (f (φ n))) D atTop S := by
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hUni ε hε] with n hn y
    simpa only [comp_apply,hSame y] using hn y
  have hFU : TendstoUniformlyOn (fun n=>f (φ n)) g atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hC0 ε hε)
  have hD (z : P) (hz : z∈ball p γ) : HasFDerivAt g (D z) z :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hDU.mono ball_subset_closedBall)
      (fun n y hy=>((hN _ (hAfter (τ n))).2.1 y (ball_subset_closedBall hy)).1.hasFDerivAt)
      (fun _ hy=>hFU.tendsto_at (ball_subset_closedBall hy)) hz
  have hC1 : ContDiffOn ℝ 1 g (ball p γ) := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=0) isOpen_ball).mpr
    refine ⟨fun z hz=>(hD z hz).differentiableAt.differentiableWithinAt,by simp,
      contDiffOn_zero.mpr ((hDC.mono ball_subset_closedBall).congr (fun z hz=>(hD z hz).fderiv))⟩
  exact ⟨φ,D,hφ,hFU,hDU,hDC,hD,hC1⟩

#print axioms native_bishop_CR_fixed_window_C1_of_actual_operator_modulus
end CannasHarness.Smooth.Ch11HoferNativeBubble
