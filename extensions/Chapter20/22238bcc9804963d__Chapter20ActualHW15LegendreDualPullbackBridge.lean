import CannasHarness.Chapter20ActualHW15LegendreGraphExact

/-! Checked conditional assembly of the final dual graph identities.
Its explicit inputs are the actual global Legendre diffeomorphism and
the previously established value formula, not the derivative conclusion. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff
namespace CannasHarness.Legendre.Ch20

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => (V →L[ℝ] ℝ)

def hw15LiteralDualValue (F : V → ℝ) (ℓ : D) : ℝ :=
  sSup (range fun p : V => ℓ p - F p)

theorem hw15GraphPairingMinusFunction_smooth {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (hw15GraphPairingMinusFunction V F) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  change ContDiff ℝ ∞ (fun x : V => fderiv ℝ F x x - F x)
  exact (hd.clm_apply contDiff_id).sub hF

theorem homework15_8_dual_value_pullback_bridge {F : V → ℝ} (hF : ContDiff ℝ ∞ F)
    (hvalue : ∀ p : V, hw15LiteralDualValue V F (fderiv ℝ F p) = fderiv ℝ F p p - F p) :
    hw15GraphPullback V F (hw15SecondTautological V) =
      extDeriv (fun p : V =>
        constOfIsEmpty ℝ V (Fin 0) (hw15LiteralDualValue V F (hw15LegendreGraph V F p).2)) := by
  rw [homework15_8_second_tautological_graph_pullback V hF]
  have he : ∀ p : V, hw15GraphPairingMinusFunction V F p =
      hw15LiteralDualValue V F (hw15LegendreGraph V F p).2 :=
    fun p => (hvalue p).symm
  simp_rw [he]

theorem hw15DualValue_eq_inverse_envelope {F : V → ℝ}
    (e : V ≃ₜ D) (he : ∀ p, e p = fderiv ℝ F p)
    (hvalue : ∀ p : V, hw15LiteralDualValue V F (fderiv ℝ F p) = fderiv ℝ F p p - F p) :
    hw15LiteralDualValue V F = hw15GraphPairingMinusFunction V F ∘ e.symm := by
  funext ℓ
  have hgrad : fderiv ℝ F (e.symm ℓ) = ℓ := (he _).symm.trans (e.right_inv ℓ)
  have hv := hvalue (e.symm ℓ)
  rw [hgrad] at hv
  change hw15LiteralDualValue V F ℓ = fderiv ℝ F (e.symm ℓ) (e.symm ℓ) - F (e.symm ℓ)
  rw [hgrad]
  exact hv

/-- From the native global diffeomorphism and its actual dual value formula,
derive the derivative of the dual. In particular this is not an input
assuming that the inverse is the dual transform. -/
theorem homework15_8_inverse_dual_transform_bridge {F : V → ℝ} (hF : ContDiff ℝ ∞ F)
    (e : V ≃ₜ D) (he : ∀ p, e p = fderiv ℝ F p) (hS : ContDiff ℝ ∞ e.symm)
    (hvalue : ∀ p : V, hw15LiteralDualValue V F (fderiv ℝ F p) = fderiv ℝ F p p - F p) :
    ContDiff ℝ ∞ (hw15LiteralDualValue V F) ∧
      ∀ ℓ : D, fderiv ℝ (hw15LiteralDualValue V F) ℓ = ContinuousLinearMap.apply ℝ ℝ (e.symm ℓ) := by
  have hv := hw15DualValue_eq_inverse_envelope V e he hvalue
  have hSm := hw15GraphPairingMinusFunction_smooth V hF
  constructor
  · rw [hv]
    exact hSm.comp hS
  intro ℓ
  apply ContinuousLinearMap.ext
  intro w
  let p := e.symm ℓ
  have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hHd : DifferentiableAt ℝ (fderiv ℝ F) p := hF'.differentiable (by simp) p
  have he_inv : (fderiv ℝ F) ∘ e.symm = id := by
    funext z
    exact (he _).symm.trans (e.right_inv z)
  have hs := (hS.differentiable (by simp) ℓ).hasFDerivAt
  have hcomp := hHd.hasFDerivAt.comp ℓ hs
  change HasFDerivAt (fderiv ℝ F ∘ (e.symm : D → V))
    ((fderiv ℝ (fderiv ℝ F) p).comp (fderiv ℝ e.symm ℓ)) ℓ at hcomp
  rw [he_inv] at hcomp
  have hc := congrArg (fun L : D →L[ℝ] D => L w)
    (hcomp.unique (hasFDerivAt_id ℓ))
  change (fderiv ℝ (fderiv ℝ F) p) (fderiv ℝ e.symm ℓ w) = w at hc
  have hD := ((hSm.differentiable (by simp) p).hasFDerivAt.comp ℓ hs).fderiv
  change fderiv ℝ (hw15GraphPairingMinusFunction V F ∘ (e.symm : D → V)) ℓ =
    (fderiv ℝ (hw15GraphPairingMinusFunction V F) p).comp (fderiv ℝ e.symm ℓ) at hD
  rw [hv,hD]
  change fderiv ℝ (hw15GraphPairingMinusFunction V F) p (fderiv ℝ e.symm ℓ w) = w p
  rw [hw15GraphPairingMinusFunction_fderiv V hF,hc]

#print axioms homework15_8_dual_value_pullback_bridge
#print axioms homework15_8_inverse_dual_transform_bridge
end CannasHarness.Legendre.Ch20
