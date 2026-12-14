import CannasHarness.Chapter19ActualPrintedSecondCoercivity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory Module
open scoped ContDiff Interval
open CannasHarness.Ch19ActualSecondVariation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

theorem raw_literal_three_separate_integral_estimates
    (B : Basis ι ℝ E) (U : Set E) (F : E × E → ℝ) (γ : ℝ → E) (p q : ℝ)
    (hpq : p < q) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hγ : ContDiffOn ℝ ∞ γ (Icc p q)) (hγU : MapsTo γ (Icc p q) U)
    (hLegendre : ∀ x ∈ U, ∀ v w : E, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun y : E => F (x,y))) v w w) :
    ∃ C D m : ℝ, 0 < C ∧ 0 < D ∧ 0 < m ∧
      ∀ a b : ℝ, p ≤ a → a < b → b ≤ q → ∀ c : ℝ → E,
        ContDiffOn ℝ 1 c (Icc a b) →
        let z := fun t => (γ t, derivWithin γ (Icc a b) t)
        let w := derivWithin c (Icc a b)
        let H := fun (x u v : E × E) =>
          deriv (fun s : ℝ => deriv (fun r : ℝ => F (x + s • u + r • v)) 0) 0
        |∫ t in a..b, ∑ i, ∑ j, H (z t) (B i,0) (B j,0) * B.repr (c t) i *
          B.repr (c t) j| ≤ C * (∫ t in a..b, ‖c t‖^2) ∧
        |2 * (∫ t in a..b, ∑ i, ∑ j, H (z t) (B i,0) (0,B j) * B.repr (c t) i *
          B.repr (w t) j)| ≤ D * Real.sqrt (∫ t in a..b, ‖c t‖^2) *
            Real.sqrt (∫ t in a..b, ‖w t‖^2) ∧
        m * (∫ t in a..b, ‖w t‖^2) ≤
          ∫ t in a..b, ∑ i, ∑ j, H (z t) (0,B i) (0,B j) * B.repr (w t) i * B.repr (w t) j := by
  obtain ⟨C,D,m,hC,hD,hm,hest⟩ :=
    actual_printed_three_uniform_L2_estimates B U F γ p q hpq hU hF hγ hγU hLegendre
  refine ⟨C,D,m,hC,hD,hm,?_⟩
  intro a b hpa hab hbq c hc
  have h := hest a b hpa hab hbq c hc
  simp only [actualL2_sq hab.le] at h
  simpa [printedI, printedII, printedIII, printedSecondBlock, scalarSecondPartial, actualL2,
    squaredMass, physicalPhase, posDirection, velDirection] using h

theorem raw_strict_true_second_derivative_no_stationarity
    (B : Basis ι ℝ E) (U : Set E) (F : E × E → ℝ) (γ : ℝ → E) (p q : ℝ)
    (hpq : p < q) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hγ : ContDiffOn ℝ ∞ γ (Icc p q)) (hγU : MapsTo γ (Icc p q) U)
    (hLegendre : ∀ x ∈ U, ∀ v w : E, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun y : E => F (x,y))) v w w) :
    ∃ C D m : ℝ, 0 < C ∧ 0 < D ∧ 0 < m ∧ 0 < Real.pi*min 1 (m/(C+D)) ∧
      ∀ a b : ℝ, p ≤ a → a < b → b ≤ q → b-a < Real.pi*min 1 (m/(C+D)) →
        ∀ c : ℝ → E, ContDiffOn ℝ ∞ c (Icc a b) → c a = 0 → c b = 0 →
          (∃ t ∈ Icc a b, c t ≠ 0) →
        0 < deriv (deriv (fun s : ℝ => ∫ t in a..b,
          F (γ t + s • c t, derivWithin (fun y => γ y + s • c y) (Icc a b) t))) 0 := by
  obtain ⟨C,D,m,hC,hD,hm,hδ,h⟩ :=
    actual_printed_uniform_short_positive_second_derivative B U F γ p q hpq hU hF hγ hγU hLegendre
  exact ⟨C,D,m,hC,hD,hm,hδ,fun a b hpa hab hbq hr c hc ha hb hnon =>
    (h a b hpa hab hbq hr c hc ha hb hnon).2⟩

#print axioms raw_literal_three_separate_integral_estimates
#print axioms raw_strict_true_second_derivative_no_stationarity
