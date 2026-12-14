import CannasHarness.Chapter11HoferActualNativeAngularActionFTC

/-! Uniform vanishing of the actual signed contact integrals on real
angular intervals whose length tends to zero. The hypotheses are
stated for the same actual family, not inferred from finite energy. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace CannasHarness.Smooth.Ch11HoferActualAngularAction
open Set Filter
open scoped Topology
open Ch11HoferActualSeparatedMarks

structure ActualHoferUniformAngularFamily (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ρ : ι → ℝ
  u : ι → ℂ
  η : ι → ℂ
  mark : Fin 3 → ℂ
  f : ι → ℂ → E
  Df : ι → ℂ → ℂ →L[ℝ] E
  α : ι → E → E →L[ℝ] ℝ
  κ : ℝ
  r : ℝ
  δ : ℝ
  G : ℝ
  A : ℝ
  κ_pos : 0 < κ
  r_pos : 0 < r
  G_nonneg : 0 ≤ G
  A_nonneg : 0 ≤ A
  radius_nonneg : ∀ i, 0 ≤ ρ i
  radius_lt_one : ∀ i, ρ i < 1
  center_unit : ∀ i, u i ∈ actualHoferSourceCircle
  phase_unit : ∀ i, η i ∈ actualHoferSourceCircle
  marks_on_circle : ∀ j, mark j ∈ actualHoferSourceCircle
  source_mark_separation : ∀ ⦃j k : Fin 3⦄, j ≠ k → κ ≤ ‖mark j - mark k‖
  boundary_modulus : ∀ i, ∀ v ∈ actualHoferSourceCircle, ∀ w ∈ actualHoferSourceCircle,
    ‖v-w‖ < r → dist (f i v) (f i w) < δ
  target_mark_separation : ∀ i, ∀ ⦃j k : Fin 3⦄, j ≠ k → δ ≤
    dist (f i (actualHoferBoundaryFraction (ρ i) (u i) (η i) (mark j)))
      (f i (actualHoferBoundaryFraction (ρ i) (u i) (η i) (mark k)))
  derivative_actual : ∀ i, ∀ z ∈ actualHoferSourceCircle, HasFDerivAt (f i) (Df i z) z
  derivative_continuous : ∀ i, ContinuousOn (Df i) actualHoferSourceCircle
  covector_continuous : ∀ i, ContinuousOn (fun z => α i (f i z)) actualHoferSourceCircle
  derivative_cap : ∀ i, ∀ z ∈ actualHoferSourceCircle, ‖Df i z‖ ≤ G
  covector_cap : ∀ i, ∀ z ∈ actualHoferSourceCircle, ‖α i (f i z)‖ ≤ A

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ActualHoferUniformAngularFamily.signedAction
    (F : ActualHoferUniformAngularFamily ι E) (i : ι) (a b : ℝ) : ℝ :=
  actualHoferReparametrizedNativeAction (F.f i) (F.α i) (F.ρ i) (F.u i) (F.η i) a b

def ActualHoferUniformAngularFamily.actionSlopeCap (F : ActualHoferUniformAngularFamily ι E) : ℝ :=
  2*F.A*F.G/actualHoferGaugeMargin F.κ F.r

theorem actual_hofer_uniform_angular_action_slope_nonnegative (F : ActualHoferUniformAngularFamily ι E) :
    0 ≤ F.actionSlopeCap := by
  unfold ActualHoferUniformAngularFamily.actionSlopeCap
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) F.A_nonneg) F.G_nonneg)
    (actual_hofer_gauge_margin_positive F.κ_pos F.r_pos).le

theorem actual_hofer_uniform_angular_action_length_bound (F : ActualHoferUniformAngularFamily ι E)
    (i : ι) (a b : ℝ) : |F.signedAction i a b| ≤ F.actionSlopeCap * |b-a| := by
  have hc := actual_hofer_same_reparametrized_contact_density_is_continuous
    (F.radius_nonneg i) (F.radius_lt_one i) (F.center_unit i) (F.phase_unit i)
    (F.f i) (F.Df i) (F.α i) (F.derivative_actual i) (F.derivative_continuous i)
    (F.covector_continuous i)
  refine actual_hofer_native_action_bound_of_actual_density
    (F.f i) (F.α i) (F.ρ i) (F.u i) (F.η i) hc a b F.actionSlopeCap ?_
  intro t _
  exact actual_hofer_true_contact_density_uniform_after_normalizing (F.radius_nonneg i) (F.radius_lt_one i)
    F.κ_pos F.r_pos (F.center_unit i) (F.phase_unit i) F.mark F.marks_on_circle
    F.source_mark_separation (F.f i) (F.Df i) (F.α i) (F.boundary_modulus i)
    (F.target_mark_separation i) (F.derivative_actual i) (F.derivative_cap i) (F.covector_cap i) t

theorem actual_hofer_uniform_angular_action_no_shrinking_interval_concentration
    (F : ActualHoferUniformAngularFamily ι E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (i : ι) (a b : ℝ), |b-a| < δ → |F.signedAction i a b| < ε := by
  have hK := actual_hofer_uniform_angular_action_slope_nonnegative F
  have hP : 0 < F.actionSlopeCap + 1 := by linarith only [hK]
  refine ⟨ε/(F.actionSlopeCap+1),div_pos hε hP,?_⟩
  intro i a b h
  have hp := (lt_div_iff₀ hP).1 h
  calc
    _ ≤ F.actionSlopeCap * |b-a| := actual_hofer_uniform_angular_action_length_bound F i a b
    _ ≤ (F.actionSlopeCap+1) * |b-a| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < ε := by linarith only [hp]

theorem actual_hofer_uniform_angular_action_tends_zero_on_shrinking_intervals
    (F : ActualHoferUniformAngularFamily ι E) {l : Filter ι} (a b : ι → ℝ)
    (hLength : Tendsto (fun i => |b i - a i|) l (𝓝 0)) :
    Tendsto (fun i => F.signedAction i (a i) (b i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := actual_hofer_uniform_angular_action_no_shrinking_interval_concentration F hε
  filter_upwards [Metric.tendsto_nhds.1 hLength δ hδ] with i hi
  rw [Real.dist_eq,sub_zero,abs_abs] at hi
  rw [Real.dist_eq,sub_zero]
  exact h i (a i) (b i) hi

#print axioms actual_hofer_uniform_angular_action_slope_nonnegative
#print axioms actual_hofer_uniform_angular_action_length_bound
#print axioms actual_hofer_uniform_angular_action_no_shrinking_interval_concentration
#print axioms actual_hofer_uniform_angular_action_tends_zero_on_shrinking_intervals

end CannasHarness.Smooth.Ch11HoferActualAngularAction
