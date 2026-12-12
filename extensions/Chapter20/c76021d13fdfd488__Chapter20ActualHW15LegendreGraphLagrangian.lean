import CannasHarness.Chapter20ActualHW15LegendreGraphExact
import Mathlib.Data.Fin.VecNotation

/-! The actual printed signed cotangent form and the exact self-orthogonality
of every tangent space to the Legendre graph, for both forms. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => (V →L[ℝ] ℝ)
local notation "P" => (V × D)

private theorem hw15FirstTautological_derivative_eval (z w : P) (v : Fin 1 → P) :
    fderiv ℝ (fun q => hw15FirstTautological V q v) z w = w.2 (v 0).1 := by
  let L := (ContinuousLinearMap.apply ℝ ℝ (v 0).1).comp (snd ℝ V D)
  have he : (fun q => hw15FirstTautological V q v) = L :=
    funext fun q => hw15FirstTautological_eval V q v
  rw [he,L.fderiv]
  rfl

theorem hw15FirstCanonicalForm_eval (z : P) (w : Fin 2 → P) :
    hw15FirstCanonicalForm V z w = (w 0).2 (w 1).1 - (w 1).2 (w 0).1 := by
  have hD := (hw15FirstTautological_smooth V).differentiable (by simp) z
  rw [hw15FirstCanonicalForm,extDeriv_apply hD,Fin.sum_univ_two]
  simp only [hw15FirstTautological_derivative_eval,Fin.val_zero,Fin.val_one,pow_zero,pow_one,
    one_smul,neg_one_smul]
  rfl

/-- The graph's actual tangent image equals its own symplectic orthogonal.
This is the Lagrangian condition, with no assumption of prescribed rank. -/
theorem homework15_8_graph_tangent_lagrangian_both {F : V → ℝ}
    (hF : ContDiff ℝ ∞ F) (p : V) (w : P) :
    ((∀ v : V, hw15FirstCanonicalForm V (hw15LegendreGraph V F p)
      ![fderiv ℝ (hw15LegendreGraph V F) p v,w] = 0) ↔
      w ∈ range (fderiv ℝ (hw15LegendreGraph V F) p)) ∧
    ((∀ v : V, hw15SecondCanonicalForm V (hw15LegendreGraph V F p)
      ![fderiv ℝ (hw15LegendreGraph V F) p v,w] = 0) ↔
      w ∈ range (fderiv ℝ (hw15LegendreGraph V F) p)) := by
  let H := fderiv ℝ (fderiv ℝ F) p
  have hr : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  have hs (u v : V) : H u v = H v u := hF.contDiffAt.isSymmSndFDerivAt hr u v
  have hD (u : V) : fderiv ℝ (hw15LegendreGraph V F) p u = (u,H u) := by
    rw [hw15LegendreGraph_fderiv V hF]
    rfl
  have hfirst (v : V) :
      hw15FirstCanonicalForm V (hw15LegendreGraph V F p)
        ![fderiv ℝ (hw15LegendreGraph V F) p v,w] = H v w.1 - w.2 v := by
    rw [hw15FirstCanonicalForm_eval,hD]
    rfl
  have hrange :
      (∀ v : V, H v w.1 - w.2 v = 0) ↔ w ∈ range (fderiv ℝ (hw15LegendreGraph V F) p) := by
    constructor
    · intro h
      refine ⟨w.1,?_⟩
      rw [hD]
      refine Prod.ext rfl (ContinuousLinearMap.ext fun v => ?_)
      rw [← hs v w.1]
      exact sub_eq_zero.mp (h v)
    · rintro ⟨u,rfl⟩ v
      rw [hD]
      change H v u - H u v = 0
      exact sub_eq_zero.mpr (hs v u)
  refine ⟨?_,?_⟩
  · simpa only [hfirst] using hrange
  · have he (v : V) :
      hw15SecondCanonicalForm V (hw15LegendreGraph V F p)
          ![fderiv ℝ (hw15LegendreGraph V F) p v,w] = 0 ↔
        hw15FirstCanonicalForm V (hw15LegendreGraph V F p)
          ![fderiv ℝ (hw15LegendreGraph V F) p v,w] = 0 := by
      rw [homework15_7_first_canonical_eq_neg_second V]
      simp only [Pi.neg_apply,ContinuousAlternatingMap.neg_apply,neg_eq_zero]
    simpa only [he,hfirst] using hrange

#print axioms hw15FirstCanonicalForm_eval
#print axioms homework15_8_graph_tangent_lagrangian_both
end CannasHarness.Legendre.Ch20
