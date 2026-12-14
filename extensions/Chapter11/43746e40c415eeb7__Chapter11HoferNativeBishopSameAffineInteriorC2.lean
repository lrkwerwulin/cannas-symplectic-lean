import CannasHarness.Chapter11HoferNativeBishopSameAffineSecondOperatorModulus
import CannasHarness.Chapter11HoferNativeBishopActualInteriorC1Ascoli

/-! Refine the actual already fixed local C¹ subsequence, not a
new function family. Applying the fixed-window Ascoli theorem to
its true operator-valued first derivatives gives the real Hessian
and C² of the same original local chart limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19700000
set_option synthInstance.maxHeartbeats 1230000
noncomputable section
open Set Filter Function Metric Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "L" => P→L[ℝ]F

theorem NativeBishopActualSmallSignedCRWindow.refine_given_local_C1_to_true_local_C2
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0))
    {φ : ℕ→ℕ} {D : P→L}
    (hFirst : NativeBishopActualInteriorChartC1 x (B.domainRadius/32)
      (fun n z=>W.chart (a n z,u n z)) (fun z=>W.chart ((g z).1,W.v z)) φ D) :
    let f := fun n z=>W.chart (a n z,u n z)
    let f₀ := fun z=>W.chart ((g z).1,W.v z)
    let r := B.domainRadius/512
    ∃ (τ : ℕ→ℕ) (H : P→P→L[ℝ]L),StrictMono τ ∧ StrictMono (φ∘τ) ∧
      TendstoUniformlyOn (fun n=>f (φ (τ n))) f₀ atTop (closedBall x r) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (f (φ (τ n)))) D atTop (closedBall x r) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (fderiv ℝ (f (φ (τ n))))) H atTop (closedBall x r) ∧
      ContinuousOn H (closedBall x r) ∧
      (∀ z∈ball x r,HasFDerivAt (fderiv ℝ f₀) (H z) z) ∧ ContDiffOn ℝ 2 f₀ (ball x r) := by
  intro f f₀ r
  let r₁ := B.domainRadius/32
  have hr : r≤r₁ := by dsimp [r,r₁]; linarith [B.domain_pos]
  have hSub : closedBall x r⊆closedBall x r₁ := closedBall_subset_closedBall hr
  let rowD := fun n=>fderiv ℝ (f (φ n))
  obtain ⟨G₂,L₂,_,_,hLate⟩ := B.same_actual_second_operator_modulus hη
  have hLate' : ∀ᶠ n in atTop,
      ContinuousOn (fderiv ℝ (rowD n)) (closedBall x r) ∧
      (∀ z∈closedBall x r,DifferentiableAt ℝ (rowD n) z ∧ ‖fderiv ℝ (rowD n) z‖≤G₂) ∧
      ∀ z w : P,z∈closedBall x r→w∈closedBall x r→
        ‖fderiv ℝ (rowD n) z-fderiv ℝ (rowD n) w‖≤L₂*Real.sqrt (dist z w) :=
    hFirst.strict_subsequence.tendsto_atTop.eventually hLate
  obtain ⟨τ,H,hSecond⟩ := native_bishop_CR_fixed_window_C1_of_actual_operator_modulus x r
    rowD D G₂ L₂ (hFirst.actual_operator_limit.mono hSub) hLate'
  have hD (z : P) (hz : z∈ball x r) : fderiv ℝ f₀ z=D z :=
    (hFirst.actual_derivative z (ball_subset_ball hr hz)).fderiv
  have hF (z : P) (hz : z∈ball x r) : HasFDerivAt (fderiv ℝ f₀) (H z) z :=
    (hSecond.actual_derivative z hz).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ball.mem_nhds hz] with y hy; exact hD y hy)
  have hC : ContDiffOn ℝ 2 f₀ (ball x r) := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=1) isOpen_ball).mpr
    exact ⟨fun z hz=>(hFirst.actual_derivative z (ball_subset_ball hr hz)).differentiableAt.differentiableWithinAt,
      by simp,hSecond.limit_C1.congr hD⟩
  have hf₀ : TendstoUniformlyOn (fun n=>f (φ (τ n))) f₀ atTop (closedBall x r) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hSecond.strict_subsequence.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp (hFirst.actual_value_limit.mono hSub) ε hε)
  exact ⟨τ,H,hSecond.strict_subsequence,hFirst.strict_subsequence.comp hSecond.strict_subsequence,
    hf₀,hSecond.actual_value_limit,hSecond.actual_operator_limit,hSecond.operator_continuous,hF,hC⟩

#print axioms NativeBishopActualSmallSignedCRWindow.refine_given_local_C1_to_true_local_C2
end CannasHarness.Smooth.Ch11HoferNativeBubble
