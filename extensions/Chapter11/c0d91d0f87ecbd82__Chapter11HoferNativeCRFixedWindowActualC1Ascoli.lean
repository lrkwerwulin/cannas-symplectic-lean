import CannasHarness.Chapter11HoferNativeCRActualSharedDerivativeModulus
import CannasHarness.Chapter11HoferCompactMetricSliceAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Extract one subsequence of the given coordinate maps and their actual
operator-valued derivatives simultaneously. Both limits are uniform
on the closed square; the limiting operator is the real derivative
on its open interior, with no exterior extension claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W

structure NativeHoferCRFixedWindowC1Limit
    (p : P) (γ : ℝ) (K : Set W) (N : NNReal)
    (f : ℕ→P→W) (φ : ℕ→ℕ) (g : P→W) (D : P→L) : Prop where
  strict_subsequence : StrictMono φ
  values_continuous : ContinuousOn g (closedBall p γ)
  derivatives_continuous : ContinuousOn D (closedBall p γ)
  values_in_range : MapsTo g (closedBall p γ) K
  derivatives_bounded : ∀ z∈closedBall p γ,‖D z‖≤(N:ℝ)
  values_uniform : TendstoUniformlyOn (fun k=>f (φ k)) g atTop (closedBall p γ)
  derivatives_uniform : TendstoUniformlyOn (fun k=>fderiv ℝ (f (φ k))) D atTop (closedBall p γ)
  has_derivative : ∀ z∈ball p γ,HasFDerivAt g (D z) z
  c1 : ContDiffOn ℝ 1 g (ball p γ)

theorem NativeHoferCRFixedWindowC1Limit.interior_uniform_actual_derivative
    {p : P} {γ : ℝ} {K : Set W} {N : NNReal}
    {f : ℕ→P→W} {φ : ℕ→ℕ} {g : P→W} {D : P→L}
    (h : NativeHoferCRFixedWindowC1Limit p γ K N f φ g D) :
    TendstoUniformlyOn (fun k=>fderiv ℝ (f (φ k))) (fderiv ℝ g) atTop (ball p γ) :=
  (h.derivatives_uniform.mono ball_subset_closedBall).congr_right (fun z hz=>(h.has_derivative z hz).fderiv.symm)

theorem native_hofer_CR_fixed_closed_window_actual_C1_subsequence
    (p : P) (γ : ℝ) (f : ℕ→P→W) {U : Set P} (hU : IsOpen U)
    (hS : closedBall p γ⊆U) (hf : ∀ k,ContDiffOn ℝ 1 (f k) U)
    (K : Set W) (hK : IsCompact K) (hRange : ∀ k,MapsTo (f k) (closedBall p γ) K)
    (N : NNReal) (hGrad : ∀ k z,z∈closedBall p γ→‖fderiv ℝ (f k) z‖≤(N:ℝ))
    (B : ℝ) (hB : 0≤B) (hMod : ∀ k z,z∈closedBall p γ→∀ w,w∈closedBall p γ→
      ‖fderiv ℝ (f k) z-fderiv ℝ (f k) w‖≤B*Real.sqrt (dist z w)) :
    ∃ (φ : ℕ→ℕ) (g : P→W) (D : P→L),NativeHoferCRFixedWindowC1Limit p γ K N f φ g D := by
  classical
  let S := closedBall p γ
  let T := K×ˢclosedBall (0:L) (N:ℝ)
  let F : ℕ→S→W×L := fun k z=>(f k z,fderiv ℝ (f k) z)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall p γ)
  have hD (k : ℕ) (z : P) (hz : z∈S) : DifferentiableAt ℝ (f k) z :=
    ((hf k z (hS hz)).contDiffAt (hU.mem_nhds (hS hz))).differentiableAt one_ne_zero
  have hLip (k : ℕ) : LipschitzOnWith N (f k) S :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (hD k) (hGrad k) (convex_closedBall p γ)
  have hFc (k : ℕ) : Continuous (F k) :=
    continuousOn_iff_continuous_restrict.mp (((hf k).continuousOn.mono hS).prodMk
      (((hf k).continuousOn_fderiv_of_isOpen hU (by rfl)).mono hS))
  have hT : IsCompact T := hK.prod (isCompact_closedBall (0:L) (N:ℝ))
  have hFT (k : ℕ) (z : S) : F k z∈T :=
    ⟨hRange k z.property,mem_closedBall_zero_iff.mpr (hGrad k z z.property)⟩
  have hMod0 : Tendsto (fun x : ℝ=>(N:ℝ)*x+B*Real.sqrt x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ=>(N:ℝ)*x+B*Real.sqrt x) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_sqrt)
    simpa only [mul_zero,Real.sqrt_zero,add_zero] using (hc.continuousAt (x:=0)).tendsto
  have hEq : Equicontinuous F := Metric.equicontinuous_of_continuity_modulus _ hMod0 F (by
    intro z w k
    change max (dist (f k z) (f k w)) (dist (fderiv ℝ (f k) z) (fderiv ℝ (f k) w))≤_
    apply max_le
    · exact ((lipschitzOnWith_iff_dist_le_mul.mp (hLip k)) z z.property w w.property).trans
        (le_add_of_nonneg_right (mul_nonneg hB (Real.sqrt_nonneg _)))
    · rw [dist_eq_norm (fderiv ℝ (f k) z)]
      exact (hMod k z z.property w w.property).trans
        (le_add_of_nonneg_left (mul_nonneg N.2 dist_nonneg)))
  obtain ⟨φ,G,hφ,hGT,hGu⟩ :=
    Ch11HoferNativeAscoli.actual_metric_slice_ascoli_subsequence F hFc T hT hFT hEq
  let g : P→W := fun z=>if hz : z∈S then (G ⟨z,hz⟩).1 else 0
  let D : P→L := fun z=>if hz : z∈S then (G ⟨z,hz⟩).2 else 0
  have hg (z : S) : g z=(G z).1 := dif_pos z.property
  have hD' (z : S) : D z=(G z).2 := dif_pos z.property
  have hgC : ContinuousOn g S := continuousOn_iff_continuous_restrict.mpr
    ((continuous_fst.comp G.continuous).congr (fun z=>(hg z).symm))
  have hDC : ContinuousOn D S := continuousOn_iff_continuous_restrict.mpr
    ((continuous_snd.comp G.continuous).congr (fun z=>(hD' z).symm))
  have hGu' : TendstoUniformlyOn (fun k z=>(f (φ k) z,fderiv ℝ (f (φ k)) z)) (fun z=>(g z,D z)) atTop S := by
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hGu ε hε] with k hk z
    simpa only [comp_apply,hg z,hD' z,Prod.mk.eta] using hk z
  have hgu : TendstoUniformlyOn (fun k=>f (φ k)) g atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hGu' ε hε] with k hk z hz
    exact (le_max_left _ _).trans_lt (hk z hz)
  have hDu : TendstoUniformlyOn (fun k=>fderiv ℝ (f (φ k))) D atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hGu' ε hε] with k hk z hz
    exact (le_max_right _ _).trans_lt (hk z hz)
  have hAg (z : P) (hz : z∈ball p γ) : HasFDerivAt g (D z) z :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hDu.mono ball_subset_closedBall)
      (fun k z hz=>(hD (φ k) z (ball_subset_closedBall hz)).hasFDerivAt)
      (fun _ hz=>hgu.tendsto_at (ball_subset_closedBall hz)) hz
  have hg1 : ContDiffOn ℝ 1 g (ball p γ) := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=0) isOpen_ball).mpr
    refine ⟨fun z hz=>(hAg z hz).differentiableAt.differentiableWithinAt,by simp,
      contDiffOn_zero.mpr ((hDC.mono ball_subset_closedBall).congr (fun z hz=>(hAg z hz).fderiv))⟩
  refine ⟨φ,g,D,⟨hφ,hgC,hDC,?_,?_,hgu,hDu,hAg,hg1⟩⟩
  · intro z hz
    exact (hg ⟨z,hz⟩).symm ▸ (hGT ⟨z,hz⟩).1
  · intro z hz
    rw [show D z=(G ⟨z,hz⟩).2 from hD' ⟨z,hz⟩]
    exact mem_closedBall_zero_iff.mp (hGT ⟨z,hz⟩).2

#print axioms NativeHoferCRFixedWindowC1Limit.interior_uniform_actual_derivative
#print axioms native_hofer_CR_fixed_closed_window_actual_C1_subsequence
end CannasHarness.Smooth.Ch11HoferNativeBoundary
