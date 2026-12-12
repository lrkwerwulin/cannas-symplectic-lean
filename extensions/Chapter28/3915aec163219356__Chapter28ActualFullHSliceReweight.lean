import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace CannasHarness.Chapter28ActualFullHSliceReweight

variable {H S S' K:Type} [Monoid H] [Fintype K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup S'] [NormedSpace ℝ S']

private def actualRealScale (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c:ℝ) (hc:c≠0) : V≃L[ℝ]V where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ V c hc
  continuous_toFun := (continuous_const.smul continuous_id : Continuous (fun x:V↦c•x))
  continuous_invFun := (continuous_const.smul continuous_id : Continuous (fun x:V↦c⁻¹•x))

/-- Actual real continuous-linear coordinate identification between
two different native slices with the same full character indexing.
The nonzero real scale is literal, not inferred from dimensions. -/
def actualFullHSliceReweight (F:S≃L[ℝ](K→ℂ)) (F':S'≃L[ℝ](K→ℂ))
    (c:ℝ) (hc:c≠0) : S≃L[ℝ]S' :=
  (F.trans (actualRealScale (K→ℂ) c hc)).trans F'.symm

theorem actualFullHSliceReweight_coordinate
    (F:S≃L[ℝ](K→ℂ)) (F':S'≃L[ℝ](K→ℂ)) (c:ℝ) (hc:c≠0) (x:S) (k:K) :
    F' (actualFullHSliceReweight F F' c hc x) k=(c:ℂ)*F x k := by
  change F' (F'.symm (c•F x)) k=(c:ℂ)*F x k
  rw [F'.apply_symm_apply]
  rfl

/-- Both full representations are intertwined, including at finite
and disconnected elements. This is the equality of the actual two
operators, not a connected-component phase calculation. -/
theorem actualFullHSliceReweight_intertwines
    (χ:H→(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (ρ':H→*(S'≃L[ℝ]S'))
    (F:S≃L[ℝ](K→ℂ)) (F':S'≃L[ℝ](K→ℂ))
    (hF:∀(h:H)(x:S)(k:K),F (ρ h x) k=(χ h k:ℂ)*F x k)
    (hF':∀(h:H)(x:S')(k:K),F' (ρ' h x) k=(χ h k:ℂ)*F' x k)
    (c:ℝ) (hc:c≠0) (h:H) (x:S) :
    actualFullHSliceReweight F F' c hc (ρ h x)=ρ' h (actualFullHSliceReweight F F' c hc x) := by
  apply F'.injective
  funext k
  rw [actualFullHSliceReweight_coordinate,hF,hF',actualFullHSliceReweight_coordinate]
  ring

theorem actualFullHSliceReweight_normSq
    (F:S≃L[ℝ](K→ℂ)) (F':S'≃L[ℝ](K→ℂ)) (c:ℝ) (hc:c≠0) (x:S) (k:K) :
    Complex.normSq (F' (actualFullHSliceReweight F F' c hc x) k)=c^2*Complex.normSq (F x k) := by
  rw [actualFullHSliceReweight_coordinate,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

/-- Positive actual weights fix the scaling in the active moment
formula; the required correction is the literal sqrt quotient. -/
theorem actualPositiveActiveScale (a b:ℝ) (ha:0<a) (hb:0<b) :
    let c := Real.sqrt (a/b)
    0<c ∧ b*c^2=a := by
  have h : 0<a/b := div_pos ha hb
  refine ⟨Real.sqrt_pos.2 h,?_⟩
  rw [Real.sq_sqrt h.le,mul_comm,div_mul_cancel₀ _ hb.ne']

#print axioms actualFullHSliceReweight_intertwines
#print axioms actualFullHSliceReweight_normSq
#print axioms actualPositiveActiveScale
end CannasHarness.Chapter28ActualFullHSliceReweight
