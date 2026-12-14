import CannasHarness.Chapter19ActualPrintedSecondVariation

/-! Literal independent audit of the real fixed-endpoint action and its
printed coordinate formula (I)+(II)+(III). The two scalar micro-parameters
move only the indicated coordinates. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory Module
open scoped ContDiff Interval

namespace CannasHarness.Ch19ActualSecondVariation.Raw

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def scalarPartial2 (F : E × E → ℝ) (p e₁ e₂ : E × E) : ℝ :=
  deriv (fun s : ℝ => deriv (fun r : ℝ => F (p + s • e₁ + r • e₂)) 0) 0

theorem raw01_literal_fixed_endpoint_chart_window (U : Set E) (γ c : ℝ → E)
    (a b : ℝ) (hU : IsOpen U) (hγ : ContinuousOn γ (Icc a b))
    (hc : ContinuousOn c (Icc a b)) (hmaps : MapsTo γ (Icc a b) U)
    (ha : c a = 0) (hb : c b = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ e ∈ Icc (-r) r,
      (∀ t ∈ Icc a b, γ t + e • c t ∈ U) ∧
      γ a + e • c a = γ a ∧ γ b + e • c b = γ b :=
  exists_actual_fixed_endpoint_affine_width U γ c a b hU hγ hc hmaps ha hb

theorem raw02_true_second_derivative_printed_I_II_III (b' : Basis ι ℝ E)
    (U : Set E) (F : E × E → ℝ) (γ c : ℝ → E) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hc : ContDiffOn ℝ ∞ c (Icc a b))
    (hmaps : MapsTo γ (Icc a b) U) (ha : c a = 0) (hb : c b = 0) :
    let A := fun e : ℝ => ∫ t in a..b,
      F (γ t + e • c t, derivWithin (fun s => γ s + e • c s) (Icc a b) t)
    let z := fun t => (γ t, derivWithin γ (Icc a b) t)
    let c' := derivWithin c (Icc a b)
    HasDerivAt (deriv A)
      ((∫ t in a..b, ∑ i, ∑ j,
        scalarPartial2 F (z t) (b' i, 0) (b' j, 0) * b'.repr (c t) i * b'.repr (c t) j) +
       2 * (∫ t in a..b, ∑ i, ∑ j,
        scalarPartial2 F (z t) (b' i, 0) (0, b' j) * b'.repr (c t) i * b'.repr (c' t) j) +
       (∫ t in a..b, ∑ i, ∑ j,
        scalarPartial2 F (z t) (0, b' i) (0, b' j) * b'.repr (c' t) i * b'.repr (c' t) j)) 0 :=
  actual_printed_action_second_variation b' U F γ c a b hab hU hF hγ hc hmaps ha hb

#print axioms raw01_literal_fixed_endpoint_chart_window
#print axioms raw02_true_second_derivative_printed_I_II_III

end CannasHarness.Ch19ActualSecondVariation.Raw
