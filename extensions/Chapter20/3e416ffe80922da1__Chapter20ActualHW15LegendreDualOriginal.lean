import CannasHarness.Chapter20ActualHW15GlobalLegendreEquivalence
import CannasHarness.Chapter20ActualHW15DirectionalHessian
import CannasHarness.Chapter20ActualHW15LegendreGraphLagrangian
import CannasHarness.Chapter20ActualHW15LegendreDualPullbackBridge

/-! Homework 15 (8): actual global smooth dual and both tautological
identities on the original embedded graph. No assumed inverse or envelope. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "D" => (V →L[ℝ] ℝ)
local notation "P" => (V × D)

/-- Every actual covector has the unique book minimum. Its actual value, with
no value-equality premise, is the closed graph pairing minus F. -/
theorem hw15_actual_unique_minimum_and_dual_value {F : V → ℝ} (hF : Differentiable ℝ F)
    (hG : HW15BookQuadraticGrowth F) (hI : Function.Injective (fderiv ℝ F))
    (ℓ : D) (p : V) (hp : fderiv ℝ F p = ℓ) :
    (∀ x : V, F p - ℓ p ≤ F x - ℓ x) ∧
      (∀ q : V, (∀ x : V, F q - ℓ q ≤ F x - ℓ x) → q = p) ∧
      hw15LiteralDualValue V F ℓ = ℓ p - F p := by
  obtain ⟨q, hq⟩ := hw15_quadratic_growth_attains_linear_perturbation hF.continuous hG ℓ
  have hqp : q = p := hI ((hw15_actual_minimum_has_original_gradient hF hq).trans hp.symm)
  subst q
  refine ⟨hq, fun a ha => hI ((hw15_actual_minimum_has_original_gradient hF ha).trans hp.symm), ?_⟩
  have hGreat : IsGreatest (range fun x : V => ℓ x - F x) (ℓ p - F p) := by
    refine ⟨⟨p,rfl⟩, ?_⟩
    rintro _ ⟨x,rfl⟩
    linarith [hq x]
  exact hGreat.isLUB.csSup_eq (range_nonempty _)

structure HW15OriginalLegendreGraphConclusion (F : V → ℝ) (e : V ≃ₜ D) : Prop where
  forward_eq_actual : ∀ p : V, e p = fderiv ℝ F p
  forward_smooth : ContDiff ℝ ∞ e
  inverse_smooth : ContDiff ℝ ∞ e.symm
  minimizes_actual : ∀ ℓ : D, ∀ x : V, F (e.symm ℓ) - ℓ (e.symm ℓ) ≤ F x - ℓ x
  minimizes_uniquely : ∀ ℓ : D, ∀ q : V, (∀ x : V, F q - ℓ q ≤ F x - ℓ x) → q = e.symm ℓ
  dual_actual_value : ∀ ℓ : D, hw15LiteralDualValue V F ℓ = -(F (e.symm ℓ) - ℓ (e.symm ℓ))
  dual_smooth : ContDiff ℝ ∞ (hw15LiteralDualValue V F)
  inverse_actual_dual : ∀ ℓ : D,
    fderiv ℝ (hw15LiteralDualValue V F) ℓ = hw15BidualEquiv V (e.symm ℓ)
  graph_embedded : ∃ g : P ≃ₜ P, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
    range (hw15LegendreGraph V F) = {z : P | (g z).2 = 0}
  both_tangents_lagrangian : ∀ (p : V) (w : P),
    ((∀ v : V, hw15FirstCanonicalForm V (hw15LegendreGraph V F p)
      ![fderiv ℝ (hw15LegendreGraph V F) p v,w] = 0) ↔
      w ∈ range (fderiv ℝ (hw15LegendreGraph V F) p)) ∧
    ((∀ v : V, hw15SecondCanonicalForm V (hw15LegendreGraph V F p)
      ![fderiv ℝ (hw15LegendreGraph V F) p v,w] = 0) ↔
      w ∈ range (fderiv ℝ (hw15LegendreGraph V F) p))
  first_tautological : hw15GraphPullback V F (hw15FirstTautological V) =
    extDeriv (fun p : V => constOfIsEmpty ℝ V (Fin 0) (F p))
  second_tautological_pairing : hw15GraphPullback V F (hw15SecondTautological V) =
    extDeriv (fun p : V => constOfIsEmpty ℝ V (Fin 0) (hw15GraphPairingMinusFunction V F p))
  second_tautological_dual : hw15GraphPullback V F (hw15SecondTautological V) =
    extDeriv (fun p : V =>
      constOfIsEmpty ℝ V (Fin 0) (hw15LiteralDualValue V F (hw15LegendreGraph V F p).2))

theorem homework15_8_actual_original_global_legendre_graph_dual {F : V → ℝ}
    (hF : ContDiff ℝ ∞ F)
    (hbook : ∀ p v : V, v ≠ 0 → ∀ t : ℝ, 0 < deriv (deriv (fun s : ℝ => F (p + s • v))) t)
    (hG : HW15BookQuadraticGrowth F) :
    ∃ e : V ≃ₜ D, HW15OriginalLegendreGraphConclusion F e := by
  have hpos := (homework15_strictly_convex_on_lines_iff_positive_hessian hF).mp hbook
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have hi := hw15_actual_legendre_injective hF hpos
  obtain ⟨e, he, hS⟩ := hw15_actual_global_legendre_smooth_equivalence hF hpos hG
  have hvalue (p : V) :
      hw15LiteralDualValue V F (fderiv ℝ F p) = fderiv ℝ F p p - F p :=
    (hw15_actual_unique_minimum_and_dual_value hd hG hi (fderiv ℝ F p) p rfl).2.2
  have hg (ℓ : D) : fderiv ℝ F (e.symm ℓ) = ℓ := (he _).symm.trans (e.right_inv ℓ)
  have hm (ℓ : D) := hw15_actual_unique_minimum_and_dual_value hd hG hi ℓ (e.symm ℓ) (hg ℓ)
  have hdual := homework15_8_inverse_dual_transform_bridge V hF e he hS hvalue
  have hsmooth : ContDiff ℝ ∞ e := by
    have H : (e : V → D) = fderiv ℝ F := funext he
    rw [H]
    exact hF.fderiv_right (by simp)
  refine ⟨e, ⟨he,hsmooth,hS,fun ℓ => (hm ℓ).1,fun ℓ => (hm ℓ).2.1,?_,
    hdual.1,?_,?_,homework15_8_graph_tangent_lagrangian_both V hF,
    homework15_8_first_tautological_graph_pullback V hF,
    homework15_8_second_tautological_graph_pullback V hF,
    homework15_8_dual_value_pullback_bridge V hF hvalue⟩⟩
  · intro ℓ
    rw [(hm ℓ).2.2,neg_sub]
  · intro ℓ
    rw [hdual.2]
    exact ContinuousLinearMap.ext fun b => (hw15BidualEquiv_eval V _ b).symm
  · have H := hw15GraphStraightening_smooth V hF
    exact ⟨hw15GraphStraightening V hF,H.1,H.2,hw15LegendreGraph_is_exact_zero_locus V hF⟩

#print axioms hw15_actual_unique_minimum_and_dual_value
#print axioms homework15_8_actual_original_global_legendre_graph_dual
end CannasHarness.Legendre.Ch20
