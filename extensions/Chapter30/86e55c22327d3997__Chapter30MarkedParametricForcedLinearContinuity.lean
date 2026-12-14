import CannasHarness.Chapter30MarkedParametricForcedLinearSolution

/-! A comparison of two literal forced solutions uses the same
one-eighth residual absorption on the compact clock. Joint
continuity follows with no normed path-space assumption. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 610000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

local notation "I" => (Icc (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)

theorem marked_closed_clock_curve_norm_bound
    {V : Type} [NormedAddCommGroup V] {f : ℝ → V} (hf : ContinuousOn f I) :
    ∃ M ≥ (0:ℝ), ∀ t ∈ I, ‖f t‖ ≤ M := by
  obtain ⟨u,_,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.2 zero_le_one⟩
    (continuous_norm.comp_continuousOn hf)
  exact ⟨‖f u‖,norm_nonneg _,(isMaxOn_iff.mp hMax)⟩

variable {P Y : Type} [NormedAddCommGroup P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "EndY" => (Y →L[ℝ] Y)


theorem MarkedParametricForcedLinearData.clock_solution_comparison
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    (D : MarkedParametricForcedLinearData S A H) {p q : P} (hp : p ∈ S) (hq : q ∈ S)
    {C : ℝ} (hC : 0 ≤ C)
    (hForce : ∀ t ∈ I, ‖(A (q,t)-A (p,t)) (markedParametricForcedLinearSolution A H (p,t))+
      (H (q,t)-H (p,t))‖ ≤ C) :
    ∀ t ∈ I, ‖markedParametricForcedLinearSolution A H (q,t)-
        markedParametricForcedLinearSolution A H (p,t)‖ ≤ (8/7:ℝ)*C := by
  let U := markedParametricForcedLinearSolution A H
  let R := fun t : ℝ => U (q,t)-U (p,t)
  let J := fun t : ℝ => (A (q,t)-A (p,t)) (U (p,t))+(H (q,t)-H (p,t))
  have hR₀ : R 0 = 0 := by
    change markedParametricForcedLinearSolution A H (q,0)-markedParametricForcedLinearSolution A H (p,0) = 0
    rw [D.initial hq,D.initial hp,sub_self]
  have hR (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt R (A (q,t) (R t)+J t) I t := by
    have hr := (D.clock_ode hq ht).sub (D.clock_ode hp ht)
    have he : A (q,t) (U (q,t))+H (q,t)-(A (p,t) (U (p,t))+H (p,t)) =
        A (q,t) (R t)+J t := by
      dsimp only [R,J]
      rw [map_sub,sub_apply]
      abel
    exact he ▸ hr
  exact marked_small_forced_residual_bound hR₀ hR (fun t ht => D.small (q,t) ⟨hq,ht⟩) hC hForce

theorem MarkedParametricForcedLinearData.parameter_uniform_continuity
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    (D : MarkedParametricForcedLinearData S A H) {p : P} (hp : p ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ S, ‖q-p‖ < d → ∀ t ∈ I,
      ‖markedParametricForcedLinearSolution A H (q,t)-markedParametricForcedLinearSolution A H (p,t)‖ < ε := by
  obtain ⟨M,hM,hBound⟩ := marked_closed_clock_curve_norm_bound (D.clock_continuousOn hp)
  let η := (ε/2)/(M+1)
  have hM₁ : 0 < M+1 := by linarith
  have hη : 0 < η := div_pos (half_pos hε) hM₁
  obtain ⟨d,hd,hD⟩ := marked_relative_product_norm_oscillation D.coefficient hp hη
  obtain ⟨e,he,hE⟩ := marked_relative_product_norm_oscillation D.forcing hp hη
  refine ⟨min d e,lt_min hd he,?_⟩
  intro q hq hqN t ht
  have h₁ := hD q hq (hqN.trans_le (min_le_left _ _))
  have h₂ := hE q hq (hqN.trans_le (min_le_right _ _))
  let U := markedParametricForcedLinearSolution A H
  have hForce (s : ℝ) (hs : s ∈ I) : ‖(A (q,s)-A (p,s)) (U (p,s))+(H (q,s)-H (p,s))‖ ≤ ε/2 := by
    calc
      _ ≤ ‖(A (q,s)-A (p,s)) (U (p,s))‖+‖H (q,s)-H (p,s)‖ := norm_add_le _ _
      _ ≤ η*M+η := add_le_add
        (((A (q,s)-A (p,s)).le_opNorm (U (p,s))).trans
          (mul_le_mul (h₁ s hs).le (hBound s hs) (norm_nonneg _) hη.le))
        (h₂ s hs).le
      _ = η*(M+1) := by ring
      _ = ε/2 := div_mul_cancel₀ _ hM₁.ne'
  exact (D.clock_solution_comparison hp hq (half_pos hε).le hForce t ht).trans_lt (by linarith)

theorem MarkedParametricForcedLinearData.joint_continuousOn
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    (D : MarkedParametricForcedLinearData S A H) :
    ContinuousOn (markedParametricForcedLinearSolution A H) (T(S)) := by
  apply marked_continuousOn_of_relative_norm_estimate
  intro z hz ε hε
  obtain ⟨d,hd,hD⟩ := D.parameter_uniform_continuity hz.1 (half_pos hε)
  obtain ⟨e,he,hE⟩ := marked_fixed_clock_norm_oscillation
    (D.clock_continuousOn hz.1) hz.2 (half_pos hε)
  refine ⟨min d e,lt_min hd he,?_⟩
  intro y hy hNear
  have hₓ : ‖y.1-z.1‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hₜ : ‖y.2-z.2‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  let U := markedParametricForcedLinearSolution A H
  have h₁ := hD y.1 hy.1 ((hₓ.trans_lt hNear).trans_le (min_le_left _ _)) y.2 hy.2
  have h₂ := hE y.2 hy.2 ((hₜ.trans_lt hNear).trans_le (min_le_right _ _))
  calc
    ‖U y-U z‖ ≤ ‖U y-U (z.1,y.2)‖+‖U (z.1,y.2)-U z‖ := by
      simpa only [dist_eq_norm] using dist_triangle (U y) (U (z.1,y.2)) (U z)
    _ < ε/2+ε/2 := add_lt_add h₁ h₂
    _ = ε := add_halves ε

end Cannas.ActualCoisotropicAffine
