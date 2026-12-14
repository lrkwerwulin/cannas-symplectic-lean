import CannasHarness.Chapter11HoferNativeBishopSamePositiveOriginActualImmersedArc

/-! Uniform genuine first derivative convergence under the actual height
chart on the same original closed-left side. The continuity of the literal
chain rule on the compact value-and-jet buffer supplies uniformity up to
the real seam. No substitute test function or assumed convergence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1260000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "Jt" => P→L[ℝ]W
local notation "Ht" => P→L[ℝ]ℝ
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

theorem actual_same_reflected_original_height_jets_tendstoUniformlyOn
    (B : NativeBishopActualRegularOriginWindow L U) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    {γ : ℝ} (hγ : γ≤B.R) {n₀ : ℕ} {ψ : ℕ→ℕ} {g : P→W} {Dg : P→Jt}
    (hG : NativeHoferCRFixedWindowC1Limit (0:P) γ (closedBall (0:W) B.δ) B.speed.toNNReal
      (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg) :
    TendstoUniformlyOn (fun n=>fderiv ℝ (fun w=>(L.trueOriginCayleyRows (ψ n+n₀) w).1))
      (fderiv ℝ (B.originTargetHeight∘g)) atTop (ball (0:P) γ∩nativeBishopClosedCayleyLeft) := by
  let k := fun n=>ψ n+n₀
  let f := fun n=>nativeHoferEvenOddExtension (B.originCoordinates (k n))
  let a := fun n w=>(L.trueOriginCayleyRows (k n) w).1
  let A₀ := B.originTargetHeight
  let Q := B.originChart
  let T := ball (0:P) γ∩nativeBishopClosedCayleyLeft
  let BV := closedBall (0:W) B.δ
  let BJ := closedBall (0:Jt) B.speed
  let R := BV×ˢBJ
  let E₀ : W×Jt→Ht := fun p=>(fderiv ℝ A₀ p.1).comp p.2
  have hK : StrictMono k := fun _ _ h=>Nat.add_lt_add_right (hG.strict_subsequence h) _
  have hLate := hK.tendsto_atTop.eventually (B.eventual_actual_true_origin_reflection hr hX hJ hJJ)
  have hR : IsCompact R := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hBV : BV⊆Q.source := B.source_eq.symm ▸ closedBall_subset_ball B.δ_lt
  have hAc : ContinuousOn (fderiv ℝ A₀) Q.source :=
    B.originTargetHeight_smooth.continuousOn_fderiv_of_isOpen Q.open_source (by simp)
  have hC : ContinuousOn E₀ R :=
    ((hAc.mono hBV).comp continuous_fst.continuousOn (fun _ hz=>hz.1)).clm_comp continuous_snd.continuousOn
  have hU := hR.uniformContinuousOn_of_continuous hC
  have hDT : ∀ z∈T,(g z,Dg z)∈R := by
    intro z hz
    have hZ := ball_subset_closedBall hz.1
    exact ⟨hG.values_in_range hZ,mem_closedBall_zero_iff.mpr
      (by simpa only [Real.coe_toNNReal _ B.speed_pos.le] using hG.derivatives_bounded z hZ)⟩
  have hD0 (z : P) (hz : z∈T) : fderiv ℝ (A₀∘g) z=E₀ (g z,Dg z) := by
    have hZ := hBV (hDT z hz).1
    have hD : DifferentiableAt ℝ A₀ (g z) :=
      ((B.originTargetHeight_smooth _ hZ).contDiffAt (Q.open_source.mem_nhds hZ)).differentiableAt (by simp)
    exact (hD.hasFDerivAt.comp z (hG.has_derivative z hz.1)).fderiv
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  filter_upwards [hLate,Metric.tendstoUniformlyOn_iff.mp hG.values_uniform d hd,
    Metric.tendstoUniformlyOn_iff.mp hG.derivatives_uniform d hd] with n hn hv hj z hz
  have hzB := ball_subset_ball hγ hz.1
  have hzC := ball_subset_closedBall hz.1
  have hPre : (f n z,fderiv ℝ (f n) z)∈R :=
    ⟨ball_subset_closedBall (hn.range hzB),mem_closedBall_zero_iff.mpr (hn.grad z hzB)⟩
  have hDist : dist (g z,Dg z) (f n z,fderiv ℝ (f n) z)<d := max_lt (hv z hzC) (hj z hzC)
  have h := hD (g z,Dg z) (hDT z hz) (f n z,fderiv ℝ (f n) z) hPre hDist
  change dist (fderiv ℝ (A₀∘g) z) (fderiv ℝ (a n) z)<ε
  rw [hD0 z hz,B.actual_original_height_derivative_eq_reflected_chart_height hr (k n) hn z hzB hz.2]
  exact h

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_reflected_original_height_jets_tendstoUniformlyOn
end CannasHarness.Smooth.Ch11HoferNativeBubble
