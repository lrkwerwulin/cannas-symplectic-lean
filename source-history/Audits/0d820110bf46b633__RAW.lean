import CannasHarness.Chapter20ActualHW15LegendreDualOriginal

/-! Independent consumer using original book hypotheses and literal Eq. (8)
operations. No manifest-supplied statement, inverse, or minimum. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ContinuousAlternatingMap
open scoped ContDiff

namespace RawHW15OriginalLegendre
open CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "D" => (V →L[ℝ] ℝ)
local notation "P" => (V × D)

theorem raw_book_quadratic_perturbation_has_unique_attained_negative_minimum
    (F : V → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (K : ℝ) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ p v : V, v ≠ 0 → ∀ t : ℝ, 0 < deriv (deriv (fun s : ℝ => F (p+s • v))) t)
    (hB : ∀ x : V, x ≠ 0 → 0 < B x x) (hG : ∀ x : V, B x x - K ≤ F x) (ℓ : D) :
    ∃ p : V, fderiv ℝ F p = ℓ ∧ (∀ x : V, F p - ℓ p ≤ F x - ℓ x) ∧
      (∀ q : V, (∀ x : V, F q - ℓ q ≤ F x - ℓ x) → q = p) ∧
      sSup (range fun x : V => ℓ x - F x) = -(F p - ℓ p) := by
  obtain ⟨e, h⟩ := homework15_8_actual_original_global_legendre_graph_dual hF hP ⟨B,K,hB,hG⟩
  refine ⟨e.symm ℓ,(h.forward_eq_actual _).symm.trans (e.right_inv ℓ),h.minimizes_actual ℓ,
    h.minimizes_uniquely ℓ,h.dual_actual_value ℓ⟩

theorem raw_book_graph_actual_pullbacks_and_native_bidual_inverse
    (F : V → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (K : ℝ) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ p v : V, v ≠ 0 → ∀ t : ℝ, 0 < deriv (deriv (fun s : ℝ => F (p+s • v))) t)
    (hB : ∀ x : V, x ≠ 0 → 0 < B x x) (hG : ∀ x : V, B x x - K ≤ F x) :
    let fstar := fun ℓ : D => sSup (range fun x : V => ℓ x - F x)
    ∃ e : V ≃ₜ D, (∀ x, e x = fderiv ℝ F x) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ContDiff ℝ ∞ fstar ∧
      (∀ ℓ b : D, fderiv ℝ fstar ℓ b = b (e.symm ℓ)) ∧
      (∀ p : V,
        hw15GraphPullback V F (hw15FirstTautological V) p =
          extDeriv (fun x : V => constOfIsEmpty ℝ V (Fin 0) (F x)) p) ∧
      (∀ p : V,
        hw15GraphPullback V F (hw15SecondTautological V) p =
          extDeriv (fun x : V => constOfIsEmpty ℝ V (Fin 0) (fstar (fderiv ℝ F x))) p) ∧
      (∀ (p : V) (w : P),
        ((∀ v : V, hw15FirstCanonicalForm V (p,fderiv ℝ F p)
            ![fderiv ℝ (fun x : V => (x,fderiv ℝ F x)) p v,w] = 0) ↔
          w ∈ range (fderiv ℝ (fun x : V => (x,fderiv ℝ F x)) p)) ∧
        ((∀ v : V, hw15SecondCanonicalForm V (p,fderiv ℝ F p)
            ![fderiv ℝ (fun x : V => (x,fderiv ℝ F x)) p v,w] = 0) ↔
          w ∈ range (fderiv ℝ (fun x : V => (x,fderiv ℝ F x)) p))) := by
  dsimp only
  obtain ⟨e, h⟩ := homework15_8_actual_original_global_legendre_graph_dual hF hP ⟨B,K,hB,hG⟩
  refine ⟨e,h.forward_eq_actual,h.forward_smooth,h.inverse_smooth,h.dual_smooth,?_,
    fun p => congrFun h.first_tautological p,fun p => congrFun h.second_tautological_dual p,
    h.both_tangents_lagrangian⟩
  intro ℓ b
  change fderiv ℝ (hw15LiteralDualValue V F) ℓ b = b (e.symm ℓ)
  rw [h.inverse_actual_dual,hw15BidualEquiv_eval]

#print axioms raw_book_quadratic_perturbation_has_unique_attained_negative_minimum
#print axioms raw_book_graph_actual_pullbacks_and_native_bidual_inverse
end RawHW15OriginalLegendre
