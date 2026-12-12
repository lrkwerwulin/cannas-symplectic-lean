import CannasHarness.Chapter11HoferNativeBishopCountableCayleyCoveredEnergy

/-! A strict diagonal of the already selected original sequence
cannot change the actual value or first-derivative limit in the
genuine overlap. Its moving original centers are the same indices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W

theorem native_hofer_countable_refinement_retains_original_base_values_and_jets
    {f : ℕ→P→W} {μ τ : ℕ→ℕ} {p₁ p₂ : P} {r₁ r₂ : ℝ} {C₀ : Set W} {N₀ : NNReal}
    {g₀ g : P→W} {D₀ D : P→L} {p : ℕ→P} {r : ℕ→ℝ} {C : ℕ→Set W} {N : ℕ→NNReal}
    (ho : NativeHoferCRTwoWindowC1Limit p₁ p₂ r₁ r₂ C₀ N₀ f μ g₀ D₀)
    (h : NativeHoferCRCountableActualClosedWindowLimit p r C N (f∘μ) τ g D) :
    let A := (ball p₁ r₁∪ball p₂ r₂)∩(⋃ i,ball (p i) (r i))
    EqOn g g₀ A ∧ EqOn (fderiv ℝ g) (fderiv ℝ g₀) A := by
  constructor
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.2
    have hClosed : z∈closedBall p₁ r₁∪closedBall p₂ r₂ :=
      hz.1.elim (fun h₁=>Or.inl (ball_subset_closedBall h₁)) (fun h₂=>Or.inr (ball_subset_closedBall h₂))
    exact tendsto_nhds_unique ((h.every_window i).values_uniform.tendsto_at (ball_subset_closedBall hi))
      ((ho.one_value_limit.tendsto_at hClosed).comp h.original_subsequence.tendsto_atTop)
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.2
    have hClosed : z∈closedBall p₁ r₁∪closedBall p₂ r₂ :=
      hz.1.elim (fun h₁=>Or.inl (ball_subset_closedBall h₁)) (fun h₂=>Or.inr (ball_subset_closedBall h₂))
    rw [(h.true_derivative z hz.2).fderiv,(ho.actual_union_derivative z hz.1).fderiv]
    exact tendsto_nhds_unique ((h.every_window i).derivatives_uniform.tendsto_at (ball_subset_closedBall hi))
      ((ho.one_derivative_limit.tendsto_at hClosed).comp h.original_subsequence.tendsto_atTop)

theorem native_hofer_countable_refinement_keeps_original_moving_center_and_true_bound
    {f : ℕ→P→W} {μ τ : ℕ→ℕ} {p₁ p₂ : P} {r₁ r₂ : ℝ} {C₀ : Set W} {N₀ : NNReal}
    {g₀ g : P→W} {D₀ D : P→L} {p : ℕ→P} {r : ℕ→ℝ} {C : ℕ→Set W} {N : ℕ→NNReal}
    (ho : NativeHoferCRTwoWindowC1Limit p₁ p₂ r₁ r₂ C₀ N₀ f μ g₀ D₀)
    (h : NativeHoferCRCountableActualClosedWindowLimit p r C N (f∘μ) τ g D)
    (z : ℕ→P) (x : P) (hx : x∈(ball p₁ r₁∪ball p₂ r₂)∩(⋃ i,ball (p i) (r i)))
    (hZ : Tendsto (fun n=>z (μ n)) atTop (𝓝 x)) (L₀ : ℝ) (hLow : L₀≤‖fderiv ℝ g₀ x‖) :
    let σ := μ∘τ
    StrictMono σ ∧ Tendsto (fun n=>z (σ n)) atTop (𝓝 x) ∧
    (∃ i,x∈ball (p i) (r i) ∧ ∀ᶠ n in atTop,z (σ n)∈(ball p₁ r₁∪ball p₂ r₂)∩ball (p i) (r i)) ∧
    Tendsto (fun n=>f (σ n) (z (σ n))) atTop (𝓝 (g x)) ∧
    Tendsto (fun n=>fderiv ℝ (f (σ n)) (z (σ n))) atTop (𝓝 (fderiv ℝ g x)) ∧
    L₀≤‖fderiv ℝ g x‖ := by
  let σ := μ∘τ
  let V := ball p₁ r₁∪ball p₂ r₂
  have hV : IsOpen V := isOpen_ball.union isOpen_ball
  obtain ⟨hG,hD⟩ := native_hofer_countable_refinement_retains_original_base_values_and_jets ho h
  obtain ⟨hStay,hJ⟩ := ho.actual_jets_at_moving_points z x hx.1 hZ
  have hNew : Tendsto (fun n=>z (σ n)) atTop (𝓝 x) := hZ.comp h.original_subsequence.tendsto_atTop
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
  have hWin : ∀ᶠ n in atTop,z (σ n)∈V∩ball (p i) (r i) :=
    hNew.eventually ((hV.inter isOpen_ball).mem_nhds ⟨hx.1,hi⟩)
  have hClosed : ∀ᶠ n in atTop,z (μ n)∈closedBall p₁ r₁∪closedBall p₂ r₂ :=
    hStay.mono (fun _ hz=>hz.elim (fun h₁=>Or.inl (ball_subset_closedBall h₁))
      (fun h₂=>Or.inr (ball_subset_closedBall h₂)))
  have hGC := ((ho.actual_union_c1.continuousOn x hx.1).continuousAt (hV.mem_nhds hx.1)).tendsto.comp hZ
  have hOld : Tendsto (fun n=>f (μ n) (z (μ n))) atTop (𝓝 (g₀ x)) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hClosed,Metric.tendstoUniformlyOn_iff.mp ho.one_value_limit _ (half_pos he),
      Metric.tendsto_nhds.mp hGC _ (half_pos he)] with n hn hU hL
    have hE : dist (f (μ n) (z (μ n))) (g₀ (z (μ n)))<e/2 := by
      rw [dist_comm]
      exact hU _ hn
    change dist (g₀ (z (μ n))) (g₀ x)<e/2 at hL
    exact (dist_triangle (f (μ n) (z (μ n))) (g₀ (z (μ n))) (g₀ x)).trans_lt (by linarith only [hE,hL])
  refine ⟨ho.first.strict_subsequence.comp h.original_subsequence,hNew,⟨i,hi,hWin⟩,?_,?_,?_⟩
  · rw [hG hx]
    exact hOld.comp h.original_subsequence.tendsto_atTop
  · rw [hD hx]
    exact hJ.comp h.original_subsequence.tendsto_atTop
  · rw [hD hx]
    exact hLow

#print axioms native_hofer_countable_refinement_retains_original_base_values_and_jets
#print axioms native_hofer_countable_refinement_keeps_original_moving_center_and_true_bound
end CannasHarness.Smooth.Ch11HoferNativeBoundary
