import CannasHarness.Chapter19ActualHW14ConstantSpeed

/-! The sharp action/length bound, and smooth genuine reparameterizations
approaching the bound even when the original native path has zero velocity. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval

namespace CannasHarness.Smooth.Ch19HW14

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem bookArcLength_nonneg (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    {a b : ℝ} (hab : a ≤ b) : 0 ≤ bookArcLength G γ a b :=
  intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)

theorem bookAction_ge_length_squared (G : SmoothRiemannianMetric E M) {γ : ℝ → M}
    {a b : ℝ} (hab : a < b) (hγ : ContMDiffOn IR IE ∞ γ (Icc a b)) :
    (bookArcLength G γ a b)^2/(b-a) ≤ bookAction G γ a b ∧
      (bookAction G γ a b = (bookArcLength G γ a b)^2/(b-a) ↔
        EqOn (bookSpeed G γ a b) (fun _ => bookArcLength G γ a b/(b-a)) (Icc a b)) := by
  let L := bookArcLength G γ a b
  let c := L/(b-a)
  have hm : (∫ t in a..b, bookSpeed G γ a b t) = (b-a)*c := by
    change L = (b-a)*(L/(b-a))
    field_simp [(sub_ne_zero.mpr hab.ne.symm)]
  obtain ⟨hl,he⟩ := integral_speed_square_eq_iff hab (bookSpeed_continuousOn G γ hab hγ) hm
  have hA : (∫ t in a..b, bookSpeed G γ a b t ^ 2) = bookAction G γ a b := by
    simp only [bookSpeed_sq,bookAction]
  have ht : (b-a)*c^2 = L^2/(b-a) := by
    dsimp only [c]
    field_simp [(sub_ne_zero.mpr hab.ne.symm)]
  rw [hA,ht] at hl he
  exact ⟨hl,he⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem bookArcLength_of_constant_speed (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    {a b c : ℝ} (hab : a ≤ b)
    (h : EqOn (bookSpeed G γ a b) (fun _ => c) (Icc a b)) :
    bookArcLength G γ a b = (b-a)*c := by
  unfold bookArcLength
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact h

/-- Regularized clock for singular paths, with the exact action bound
from the smooth positive majorant sqrt(g(γ′,γ′)+ε²). -/
theorem exists_reparam_action_approaches_length_square (G : SmoothRiemannianMetric E M)
    {a b : ℝ} (hab : a < b) {γ : ℝ → M} (hγ : ContMDiffOn IR IE ∞ γ (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ → ℝ, τ a = a ∧ τ b = b ∧
      ContMDiffOn IR IE ∞ (γ ∘ τ) (Icc a b) ∧
      bookAction G (γ ∘ τ) a b ≤ (bookArcLength G γ a b + (b-a)*ε)^2/(b-a) := by
  let w := fun t => Real.sqrt (bookSpeedSquared G γ a b t + ε^2)
  let L := bookArcLength G γ a b
  let Q := ∫ t in a..b, w t
  let T := b-a
  have hT : 0 < T := sub_pos.mpr hab
  have hpos t : 0 < bookSpeedSquared G γ a b t + ε^2 :=
    add_pos_of_nonneg_of_pos (bookSpeedSquared_nonneg G γ a b t) (sq_pos_of_pos hε)
  have hw : ContDiffOn ℝ ∞ w (Icc a b) :=
    ((bookSpeedSquared_contDiffOn G γ hab hγ).add contDiffOn_const).sqrt (fun t _ => (hpos t).ne')
  have hwSq t : w t^2 = bookSpeedSquared G γ a b t + ε^2 := Real.sq_sqrt (hpos t).le
  have hwUpper t : w t ≤ bookSpeed G γ a b t + ε := by
    have hr : 0 ≤ bookSpeed G γ a b t := Real.sqrt_nonneg _
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hr hε.le)).mp
    rw [hwSq, ← bookSpeed_sq G γ a b t]
    nlinarith [mul_nonneg hr hε.le]
  obtain ⟨τ,hτ,_,hmap,ha,hb,hq⟩ :=
    exists_actual_normalized_clock hab hw (fun t _ => Real.sqrt_pos.2 (hpos t))
  have hσ : ContMDiffOn IR IE ∞ (γ ∘ τ) (Icc a b) := hγ.comp hτ.contMDiffOn hmap
  refine ⟨τ,ha,hb,hσ,?_⟩
  have hQ : Q ≤ L+T*ε := by
    have hs := bookSpeed_continuousOn G γ hab hγ
    have hsI := hs.intervalIntegrable_of_Icc (μ := volume) hab.le
    have heI := (continuousOn_const : ContinuousOn (fun _ : ℝ => ε) (Icc a b))
      |>.intervalIntegrable_of_Icc (μ := volume) hab.le
    have hle := intervalIntegral.integral_mono_on hab.le
      (hw.continuousOn.intervalIntegrable_of_Icc (μ := volume) hab.le) (hsI.add heI)
      (fun t _ => hwUpper t)
    rw [intervalIntegral.integral_add hsI heI, intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle
  have hQn : 0 ≤ Q := intervalIntegral.integral_nonneg hab.le (fun t _ => Real.sqrt_nonneg _)
  have hupper t (ht : t ∈ Icc a b) : bookSpeedSquared G (γ ∘ τ) a b t ≤ (Q/T)^2 := by
    let k := derivWithin τ (Icc a b) t
    have hk : k * w (τ t) = Q/T := (hq t ht).2
    rw [bookSpeedSquared_comp_clock G hab ht hmap (hγ.mdifferentiableOn (by simp))
      (hτ.differentiableOn (by simp)),← hk,mul_pow,hwSq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ε)) (sq_nonneg k)
  have hNew : bookAction G (γ ∘ τ) a b ≤ Q^2/T := by
    have hi := (bookSpeedSquared_contDiffOn G (γ ∘ τ) hab hσ).continuousOn
      |>.intervalIntegrable_of_Icc (μ := volume) hab.le
    have h := intervalIntegral.integral_mono_on hab.le hi
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hab.le) hupper
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    change bookAction G (γ ∘ τ) a b ≤ T*(Q/T)^2 at h
    convert h using 1
    field_simp [hT.ne']
  exact hNew.trans (div_le_div_of_nonneg_right
    ((sq_le_sq₀ hQn (hQn.trans hQ)).2 hQ) hT.le)

#print axioms bookAction_ge_length_squared
#print axioms exists_reparam_action_approaches_length_square

end CannasHarness.Smooth.Ch19HW14
