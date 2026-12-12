import CannasHarness.Chapter20ActualHW15DualCotangentSign
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The actual graph of the Fréchet Legendre transform: global graph
straightening, tautological pullbacks and isotropy for both signed
canonical forms. The inverse dual envelope is a separate result. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => (V →L[ℝ] ℝ)
local notation "P" => (V × D)

def hw15LegendreGraph (F : V → ℝ) (p : V) : P := (p, fderiv ℝ F p)

private theorem hw15TransformSmooth {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fderiv ℝ F) :=
  hF.fderiv_right (by simp)

theorem hw15LegendreGraph_smooth {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (hw15LegendreGraph V F) :=
  contDiff_id.prodMk (hw15TransformSmooth V hF)

theorem hw15LegendreGraph_fderiv {F : V → ℝ} (hF : ContDiff ℝ ∞ F) (p : V) :
    fderiv ℝ (hw15LegendreGraph V F) p =
      (ContinuousLinearMap.id ℝ V).prod (fderiv ℝ (fderiv ℝ F) p) :=
  ((hasFDerivAt_id p).prodMk
    (((hw15TransformSmooth V hF).differentiable (by simp) p).hasFDerivAt)).fderiv

/-- A genuine global smooth change of coordinates taking the graph to the
horizontal zero section, rather than a formal embeddedness hypothesis. -/
def hw15GraphStraightening {F : V → ℝ} (hF : ContDiff ℝ ∞ F) : P ≃ₜ P where
  toFun z := (z.1, z.2 - fderiv ℝ F z.1)
  invFun z := (z.1, z.2 + fderiv ℝ F z.1)
  left_inv := by rintro ⟨p,ℓ⟩; simp
  right_inv := by rintro ⟨p,ℓ⟩; simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub ((hw15TransformSmooth V hF).continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add ((hw15TransformSmooth V hF).continuous.comp continuous_fst))

theorem hw15GraphStraightening_smooth {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (hw15GraphStraightening V hF) ∧
      ContDiff ℝ ∞ (hw15GraphStraightening V hF).symm := by
  refine ⟨?_,?_⟩
  · exact contDiff_fst.prodMk
      (contDiff_snd.sub ((hw15TransformSmooth V hF).comp contDiff_fst))
  · exact contDiff_fst.prodMk
      (contDiff_snd.add ((hw15TransformSmooth V hF).comp contDiff_fst))

theorem hw15LegendreGraph_is_exact_zero_locus {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    range (hw15LegendreGraph V F) =
      {z : P | (hw15GraphStraightening V hF z).2 = 0} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact sub_self _
  · intro hz
    have hz' : z.2 = fderiv ℝ F z.1 := sub_eq_zero.mp hz
    exact ⟨z.1,Prod.ext rfl hz'.symm⟩

def hw15GraphPullback {k : ℕ} (F : V → ℝ) (α : P → P [⋀^Fin k]→L[ℝ] ℝ)
    (p : V) : V [⋀^Fin k]→L[ℝ] ℝ :=
  (α (hw15LegendreGraph V F p)).compContinuousLinearMap (fderiv ℝ (hw15LegendreGraph V F) p)

theorem homework15_8_first_tautological_graph_pullback {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    hw15GraphPullback V F (hw15FirstTautological V) =
      extDeriv (fun x : V => constOfIsEmpty ℝ V (Fin 0) (F x)) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro w
  rw [extDeriv_constOfIsEmpty]
  change hw15FirstTautological V (hw15LegendreGraph V F p)
      (fun i => fderiv ℝ (hw15LegendreGraph V F) p (w i)) = _
  rw [hw15FirstTautological_eval,hw15LegendreGraph_fderiv V hF]
  rfl

def hw15GraphPairingMinusFunction (F : V → ℝ) (p : V) : ℝ :=
  hw15Pairing V (hw15LegendreGraph V F p) - F p

theorem hw15GraphPairingMinusFunction_fderiv {F : V → ℝ} (hF : ContDiff ℝ ∞ F) (p v : V) :
    fderiv ℝ (hw15GraphPairingMinusFunction V F) p v = fderiv ℝ (fderiv ℝ F) p v p := by
  have hD := ((hw15TransformSmooth V hF).differentiable (by simp) p).hasFDerivAt
  have h := (hD.clm_apply (hasFDerivAt_id p)).sub (hF.differentiable (by simp) p).hasFDerivAt
  have he := h.fderiv
  change fderiv ℝ (fun x : V => fderiv ℝ F x x - F x) p = _ at he
  change fderiv ℝ (fun x : V => fderiv ℝ F x x - F x) p v = _
  rw [he]
  change (fderiv ℝ F p v + fderiv ℝ (fderiv ℝ F) p v p) - fderiv ℝ F p v = _
  ring

theorem homework15_8_second_tautological_graph_pullback {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    hw15GraphPullback V F (hw15SecondTautological V) =
      extDeriv (fun x : V => constOfIsEmpty ℝ V (Fin 0) (hw15GraphPairingMinusFunction V F x)) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro w
  rw [extDeriv_constOfIsEmpty]
  change hw15SecondTautological V (hw15LegendreGraph V F p)
      (fun i => fderiv ℝ (hw15LegendreGraph V F) p (w i)) =
    fderiv ℝ (hw15GraphPairingMinusFunction V F) p (w 0)
  rw [hw15SecondTautological_eval,hw15LegendreGraph_fderiv V hF,
    hw15GraphPairingMinusFunction_fderiv V hF]
  rfl

theorem hw15LegendreGraph_isotropic_both {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    hw15GraphPullback V F (hw15FirstCanonicalForm V) = 0 ∧
      hw15GraphPullback V F (hw15SecondCanonicalForm V) = 0 := by
  have h0 : hw15GraphPullback V F (hw15FirstCanonicalForm V) = 0 := by
    funext p
    have hr : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top
    have h := extDeriv_pullback
      ((hw15FirstTautological_smooth V).differentiable (by simp) (hw15LegendreGraph V F p))
      (hw15LegendreGraph_smooth V hF).contDiffAt hr
    change extDeriv (hw15GraphPullback V F (hw15FirstTautological V)) p =
      hw15GraphPullback V F (hw15FirstCanonicalForm V) p at h
    rw [homework15_8_first_tautological_graph_pullback V hF] at h
    have hS : ContDiff ℝ ∞ (fun x : V => constOfIsEmpty ℝ V (Fin 0) (F x)) :=
      (constOfIsEmptyLIE ℝ V ℝ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hF
    rw [extDeriv_extDeriv_apply hS.contDiffAt hr] at h
    exact h.symm
  refine ⟨h0,?_⟩
  have he : hw15SecondCanonicalForm V = -hw15FirstCanonicalForm V := by
    funext z
    apply ContinuousAlternatingMap.ext
    intro w
    have h := congrArg (fun L : P [⋀^Fin 2]→L[ℝ] ℝ => L w)
      (congrFun (homework15_7_first_canonical_eq_neg_second V) z)
    change hw15FirstCanonicalForm V z w = -hw15SecondCanonicalForm V z w at h
    change hw15SecondCanonicalForm V z w = -hw15FirstCanonicalForm V z w
    linarith
  rw [he]
  funext p
  have h := congrFun h0 p
  change (hw15FirstCanonicalForm V (hw15LegendreGraph V F p)).compContinuousLinearMap
    (fderiv ℝ (hw15LegendreGraph V F) p) = 0 at h
  apply ContinuousAlternatingMap.ext
  intro w
  change -((hw15FirstCanonicalForm V (hw15LegendreGraph V F p)).compContinuousLinearMap
    (fderiv ℝ (hw15LegendreGraph V F) p) w) = 0
  rw [h]
  change -(0:ℝ) = 0
  exact neg_zero


#print axioms hw15GraphStraightening_smooth
#print axioms hw15LegendreGraph_is_exact_zero_locus
#print axioms homework15_8_first_tautological_graph_pullback
#print axioms homework15_8_second_tautological_graph_pullback
#print axioms hw15LegendreGraph_isotropic_both
end CannasHarness.Legendre.Ch20
