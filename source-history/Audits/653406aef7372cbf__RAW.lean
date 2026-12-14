import CannasHarness.Chapter19ActualWirtingerSineSharpness

/-! Independent consumer of the actual author formula and its best coefficient. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval

namespace RawSharpWirtinger
open CannasHarness.Variation.SharpWirtinger

theorem raw_book_wirtinger_original_pi_squared (a b : ℝ) (f : ℝ → ℝ)
    (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) (ha : f a = 0) (hb : f b = 0) :
    (∫ t in a..b, |derivWithin f (Icc a b) t|^2) ≥
      (Real.pi^2/(b-a)^2)*(∫ t in a..b, |f t|^2) := by
  simpa only [sq_abs] using ch19_sharp_fixed_endpoint_wirtinger hab hf ha hb

theorem raw_book_wirtinger_sharpness_on_each_interval (a b : ℝ) (hab : a < b) :
    (let f := fun t : ℝ => Real.sin ((Real.pi/(b-a))*(t-a))
     ContDiff ℝ ∞ f ∧ f a = 0 ∧ f b = 0 ∧
       0 < (∫ t in a..b, |f t|^2) ∧
       (∫ t in a..b, |derivWithin f (Icc a b) t|^2) =
          (Real.pi^2/(b-a)^2)*(∫ t in a..b, |f t|^2)) ∧
    ∀ L > Real.pi^2/(b-a)^2, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f a = 0 ∧ f b = 0 ∧
       (∫ t in a..b, |derivWithin f (Icc a b) t|^2) <
          L*(∫ t in a..b, |f t|^2) := by
  constructor
  · obtain ⟨hf,ha,hb,hm,he⟩ := ch19_actual_dirichlet_sine_attains hab
    change ContDiff ℝ ∞ (ch19DirichletSine a b) ∧ _ ∧ _ ∧ _ ∧ _
    simp only [sq_abs]
    refine ⟨hf,ha,hb,?_,he⟩
    change 0 < ∫ t in a..b, (ch19DirichletSine a b t)^2
    rw [hm]
    exact half_pos (sub_pos.mpr hab)
  · intro L hL
    simpa only [sq_abs] using ch19_actual_wirtinger_coefficient_is_optimal hab hL

#print axioms raw_book_wirtinger_original_pi_squared
#print axioms raw_book_wirtinger_sharpness_on_each_interval
end RawSharpWirtinger
