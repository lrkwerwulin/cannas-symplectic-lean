import CannasHarness.Chapter19ActualHW14PositiveClock
import CannasHarness.Chapter19ActualHW14ArcReparam

/-! Original HW14 (2), also printed in HW4 (1): an actually constructed
smooth endpoint-fixing change of parameter yields a constant-speed
representative of a regular Riemannian path. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch19HW14

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

theorem homework14_constant_speed_reparam (G : SmoothRiemannianMetric E M)
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn IR IE ∞ γ (Icc a b))
    (hreg : ∀ t ∈ Icc a b, bookVelocity (E := E) γ a b t ≠ 0) :
    ∃ τ : ℝ → ℝ, ContDiffOn ℝ ∞ τ (Icc a b) ∧ StrictMonoOn τ (Icc a b) ∧
      MapsTo τ (Icc a b) (Icc a b) ∧ τ a = a ∧ τ b = b ∧
      ContMDiffOn IR IE ∞ (γ ∘ τ) (Icc a b) ∧
      bookArcLength G (γ ∘ τ) a b = bookArcLength G γ a b ∧
      ∀ t ∈ Icc a b, bookSpeed G (γ ∘ τ) a b t = bookArcLength G γ a b/(b-a) := by
  obtain ⟨τ,hτ,hm,ht,ha,hb,hK⟩ := exists_actual_normalized_clock hab
    (bookSpeed_contDiffOn_of_regular G γ hab hγ hreg)
    (fun t ht => bookSpeed_pos_of_velocity_ne_zero G (hreg t ht))
  refine ⟨τ,hτ,hm,ht,ha,hb,hγ.comp hτ.contMDiffOn ht,
    homework14_arclength_increasing G hab hab hγ (hτ.of_le (by simp)) hm.monotoneOn ha hb,?_⟩
  intro t hmem
  obtain ⟨hd,he⟩ := hK t hmem
  rw [bookSpeed_comp_clock G hab hmem ht (hγ.mdifferentiableOn (by simp))
    (hτ.differentiableOn (by simp)),abs_of_pos hd]
  exact he

#print axioms homework14_constant_speed_reparam

end CannasHarness.Smooth.Ch19HW14
