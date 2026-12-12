import CannasHarness.CodexAIGCAlmostComplex
import CannasHarness.Chapter13PairingOperator
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! # Actual bilinear pairings of native continuous alternating two-forms -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13RawTwoFormPairing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev TwoForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E [⋀^Fin 2]→L[ℝ] ℝ

def unbundleOne : (E [⋀^Fin 1]→L[ℝ] ℝ) ≃L[ℝ] StrongDual ℝ E :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv

theorem unbundleOne_apply (A : E [⋀^Fin 1]→L[ℝ] ℝ) (u : E) : unbundleOne A u = A ![u] := by
  let c := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun w : E [⋀^Fin 1]→L[ℝ] ℝ => w ![u]) (c.apply_symm_apply A)

/-- Continuous currying of the original alternating tensor. -/
def twoFormFlat : TwoForm E →L[ℝ] E →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) (StrongDual ℝ E)
    unbundleOne.toContinuousLinearMap).comp ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap

theorem twoFormFlat_apply (w : TwoForm E) (u v : E) : twoFormFlat w u v = w ![u,v] := by
  exact unbundleOne_apply (w.curryLeft u) v

def asBilinear (w : TwoForm E) : LinearMap.BilinForm ℝ E :=
  { toFun := fun u => (twoFormFlat w u).toLinearMap
    map_add' := by
      intro u v
      exact congrArg (fun L : StrongDual ℝ E => L.toLinearMap) ((twoFormFlat w).map_add u v)
    map_smul' := by
      intro c u
      exact congrArg (fun L : StrongDual ℝ E => L.toLinearMap) ((twoFormFlat w).map_smul c u) }

theorem asBilinear_apply (w : TwoForm E) (u v : E) : asBilinear w u v = w ![u,v] :=
  twoFormFlat_apply w u v

/-- The skew identity is a theorem of the actual alternating tensor. -/
theorem twoForm_swap (w : TwoForm E) (u v : E) : w ![u,v] = -w ![v,u] := by
  have hh := w.toAlternatingMap.map_swap (![v,u]) (show (0 : Fin 2) ≠ 1 by decide)
  have he : (![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  change w ((![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1) = -w ![v,u] at hh
  rwa [he] at hh

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scalar evaluation of a smooth alternating field is genuinely smooth. -/
theorem eval_contDiffOn {s : Set X} {w : X → TwoForm E}
    (hw : ContDiffOn ℝ ∞ w s) (u v : E) :
    ContDiffOn ℝ ∞ (fun x => w x ![u,v]) s :=
  (ContinuousAlternatingMap.apply ℝ E ℝ ![u,v]).contDiff.comp_contDiffOn hw

end CannasHarness.Smooth.Ch13RawTwoFormPairing
