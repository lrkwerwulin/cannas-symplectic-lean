import CannasHarness.Chapter11HoferNativeBishopSameAffineInteriorC2
import CannasHarness.Chapter11HoferNativeBishopLocalFullOperatorUniqueness

/-! Same native coordinates, same full old row sequence. Applying
unique derivative accumulation to the first derivative functions
gives the true Hessian limit without any new row choice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19300000
set_option synthInstance.maxHeartbeats 1180000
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

theorem NativeBishopActualSmallSignedCRWindow.same_full_window_coordinate_C2
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let f := fun n z=>W.chart (a n z,u n z)
    let f₀ := fun z=>W.chart ((g z).1,W.v z)
    let r := B.domainRadius/512
    ContDiffOn ℝ 2 f₀ (ball x r) ∧
    ∀ b<r,TendstoUniformlyOn f f₀ atTop (closedBall x b) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (f n)) (fderiv ℝ f₀) atTop (closedBall x b) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (fderiv ℝ (f n))) (fderiv ℝ (fderiv ℝ f₀))
        atTop (closedBall x b) := by
  intro f f₀ r
  let r₁ := B.domainRadius/32
  let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
  have hr₁R : r₁<B.domainRadius := by dsimp [r₁]; linarith [B.domain_pos]
  have hrr₁ : r<r₁ := by dsimp [r,r₁]; linarith [B.domain_pos]
  have hSub : closedBall x r₁⊆ball x B.domainRadius := closedBall_subset_ball hr₁R
  have hC0 : TendstoUniformlyOn f f₀ atTop (closedBall x r₁) :=
    B.coordinate_C0.mono (closedBall_subset_closedBall hr₁R.le)
  obtain ⟨L₁,_,hMod⟩ := B.same_actual_derivative_holder hη
  have hLate₁ : ∀ᶠ n in atTop,
      ContinuousOn (fderiv ℝ (f n)) (closedBall x r₁) ∧
      (∀ z∈closedBall x r₁,DifferentiableAt ℝ (f n) z ∧ ‖fderiv ℝ (f n) z‖≤G) ∧
      ∀ z w : P,z∈closedBall x r₁→w∈closedBall x r₁→
        ‖fderiv ℝ (f n) z-fderiv ℝ (f n) w‖≤L₁*Real.sqrt (dist z w) := by
    filter_upwards [B.same_actual_rows,hMod] with n hn hm
    refine ⟨((hn.2.2.1.of_le (show (1:ℕ∞ω)≤∞ by simp)).continuousOn_fderiv_of_isOpen
      isOpen_ball (by rfl)).mono hSub,?_,hm⟩
    intro z hz
    exact ⟨((hn.2.2.1 z (hSub hz)).contDiffAt (isOpen_ball.mem_nhds (hSub hz))).differentiableAt (by simp),
      (hn.2.2.2 z (hSub hz)).1⟩
  obtain ⟨hC₁,hFirst⟩ :=
    native_bishop_CR_all_actual_operator_convergence_on_smaller x r₁ f f₀ G L₁ hC0 hLate₁
  obtain ⟨G₂,L₂,_,_,hLate₂⟩ := B.same_actual_second_operator_modulus hη
  obtain ⟨hC₂,hSecond⟩ := native_bishop_CR_all_actual_operator_convergence_on_smaller x r
    (fun n=>fderiv ℝ (f n)) (fderiv ℝ f₀) G₂ L₂ (hFirst r hrr₁) hLate₂
  constructor
  · apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=1) isOpen_ball).mpr
    exact ⟨(hC₁.differentiableOn one_ne_zero).mono (ball_subset_ball hrr₁.le),by simp,hC₂⟩
  · intro b hb
    have hbr₁ := hb.trans hrr₁
    exact ⟨hC0.mono (closedBall_subset_closedBall hbr₁.le),hFirst b hbr₁,hSecond b hb⟩

#print axioms NativeBishopActualSmallSignedCRWindow.same_full_window_coordinate_C2
end CannasHarness.Smooth.Ch11HoferNativeBubble
