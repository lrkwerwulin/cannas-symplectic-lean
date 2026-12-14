import CannasHarness.Chapter11ActualBishopNearRoundRadialGauge

/-! Literal independent reads: actual normalized range, an inverse estimate,
and the separation of the same given family from the original center. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
open Set Filter
open scoped NNReal Topology ComplexConjugate
open CannasHarness.Ch11ActualNearRoundBishop
namespace ActualCannasCh11NearRoundBishopSeparationRAW

theorem raw_actual_early_direction_is_two_sided
    {rho : ℝ} (hrho : 0 < rho) (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g)) :
    ∃ e : ActualBoundaryUnit ≃ₜ ActualBoundaryUnit,
      (∀ u, ‖g u‖ • (e u : ℂ) = g u) ∧
      ∀ v w, dist (e.symm v) (e.symm w) ≤ (3:ℝ)*dist v w := by
  refine ⟨actualBishopDirectionHomeomorph g hclose hlip,?_,?_⟩
  · exact actual_bishop_direction_scaled_returns hrho g hclose
  · exact (actual_bishop_direction_inverse_lipschitz g hclose hlip).dist_le_mul

theorem raw_actual_gauge_not_assumed_punctured
    (r : ActualBoundaryUnit → ℝ) (hr : Continuous r) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ v, m ≤ r v) :
    Continuous (actualBishopRadialGauge r) ∧ actualBishopRadialGauge r 0 = 0 ∧
      (∀ z : ℂ, actualBishopRadialGauge r z = 1 ↔ z ∈ Set.range (fun v => r v • (v:ℂ))) :=
  ⟨actual_bishop_radial_gauge_continuous_through_center r hr hm hlo,
    actual_bishop_radial_gauge_zero r,
    actual_bishop_radial_gauge_eq_one_iff r (fun v => hm.trans_le (hlo v))⟩

theorem raw_actual_collapsing_source_has_uniform_positive_boundary_distance
    {A I : Type*} {l : Filter A} [NeBot l] [TopologicalSpace I] [PreconnectedSpace I]
    (rho : A → ℝ) (earlier : A → ActualBoundaryUnit → ℂ)
    (hp : ∀ a, 0 < rho a)
    (hc : ∀ a u, ‖actualBishopCorotating (rho a) (earlier a) u - 1‖ ≤ (1:ℝ)/4)
    (hLip : ∀ a, LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating (rho a) (earlier a)))
    (u : ActualBoundaryUnit) (hlim : Tendsto (fun a => earlier a u) l (𝓝 0))
    {s : ℝ} (hS : 0 < s) (initial : ActualBoundaryUnit → ℂ)
    (hI : ∀ v, ‖actualBishopCorotating s initial v - 1‖ ≤ (1:ℝ)/4)
    (late : I → ℂ) (hL : Continuous late) (hAvoid : ∀ a i, late i ∉ Set.range (earlier a))
    (hSame : ∃ i v, late i = initial v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ < dist (late i) (0 : ℂ) := by
  obtain ⟨a,ha,hsep⟩ := actual_bishop_collapsing_early_family_supplies_separation
    rho earlier hp hc hLip u hlim hS initial hI late hL hAvoid hSame
  exact ⟨(3:ℝ)*rho a/4,ha,fun i => by simpa only [dist_zero_right] using hsep i⟩

#print axioms raw_actual_early_direction_is_two_sided
#print axioms raw_actual_gauge_not_assumed_punctured
#print axioms raw_actual_collapsing_source_has_uniform_positive_boundary_distance
end ActualCannasCh11NearRoundBishopSeparationRAW
