import CannasHarness.Chapter11HoferNativeBishopSameOriginalFarOriginSurvives

/-! No additional geometric row selection is necessary for true
local C1 convergence. On each strict smaller closed window, an
arbitrary bad subfamily would itself have a derivative-convergent
subfamily with the derivative of the already fixed C0 limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local notation "L" => P→L[ℝ]F

theorem native_bishop_CR_all_actual_operator_convergence_on_smaller
    (p : P) (γ : ℝ) (f : ℕ→P→F) (g : P→F) (G B : ℝ)
    (hC0 : TendstoUniformlyOn f g atTop (closedBall p γ))
    (hLate : ∀ᶠ n in atTop,
      ContinuousOn (fderiv ℝ (f n)) (closedBall p γ) ∧
      (∀ z∈closedBall p γ,DifferentiableAt ℝ (f n) z ∧ ‖fderiv ℝ (f n) z‖≤G) ∧
      (∀ z w : P,z∈closedBall p γ→w∈closedBall p γ→
        ‖fderiv ℝ (f n) z-fderiv ℝ (f n) w‖≤B*Real.sqrt (dist z w))) :
    ContDiffOn ℝ 1 g (ball p γ) ∧ ∀ b<γ,TendstoUniformlyOn (fun n=>fderiv ℝ (f n))
      (fderiv ℝ g) atTop (closedBall p b) := by
  obtain ⟨_,_,h⟩ := native_bishop_CR_fixed_window_C1_of_actual_operator_modulus p γ f g G B hC0 hLate
  refine ⟨h.limit_C1,?_⟩
  intro b hb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let Good := fun n=>∀ z∈closedBall p b,dist (fderiv ℝ g z) (fderiv ℝ (f n) z)<ε
  change ∀ᶠ n in atTop,Good n
  by_contra hn
  have hBad : ∃ᶠ n in atTop,¬Good n := by
    change ¬ (∀ᶠ n in atTop,¬¬Good n)
    exact fun h=>hn (h.mono (fun _ h=>not_not.mp h))
  obtain ⟨σ,hσ,hNo⟩ := exists_seq_forall_of_frequently hBad
  have hC₀' : TendstoUniformlyOn (f∘σ) g atTop (closedBall p γ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    exact hσ.eventually (Metric.tendstoUniformlyOn_iff.mp hC0 δ hδ)
  obtain ⟨φ,D,hD⟩ := native_bishop_CR_fixed_window_C1_of_actual_operator_modulus
    p γ (f∘σ) g G B hC₀' (hσ.eventually hLate)
  have hh : TendstoUniformlyOn (fun n=>fderiv ℝ (f (σ (φ n)))) (fderiv ℝ g) atTop (closedBall p b) :=
    (hD.actual_operator_limit.mono (closedBall_subset_closedBall hb.le)).congr_right
      (fun z hz=>(hD.actual_derivative z (closedBall_subset_ball hb hz)).fderiv.symm)
  obtain ⟨n,hGood⟩ := (Metric.tendstoUniformlyOn_iff.mp hh ε hε).exists
  exact hNo (φ n) hGood

#print axioms native_bishop_CR_all_actual_operator_convergence_on_smaller
end CannasHarness.Smooth.Ch11HoferNativeBubble
