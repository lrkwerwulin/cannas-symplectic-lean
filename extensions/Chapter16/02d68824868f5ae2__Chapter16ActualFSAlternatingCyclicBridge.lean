import CannasHarness.Chapter17ActualKahlerNativeProductForm
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Literal continuous alternation-to-bilinear coefficients: the conversion
retains both slots and its genuine derivative retains all three exterior signs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1480000
noncomputable section

open Set Function ContinuousAlternatingMap
open scoped ContDiff BigOperators
namespace CannasHarness.Ch16HW12Log

open Ch17ActualKahlerProduct

section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm-continuous linear conversion, no choice of basis or rescaling. -/
def hw12ActualAltTwoAsPairingL :
    (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] RealPairing E :=
  let P : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  let L : (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] RealPairing E :=
    ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) (E →L[ℝ] ℝ) P
  L.comp (curryLeftLI (n := 1)).toContinuousLinearMap

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hw12ActualAltTwoAsPairingL_eval (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    hw12ActualAltTwoAsPairingL E A u v = A ![u,v] := by
  change A (Matrix.vecCons u (fun _ : Fin 1 => v)) = A ![u,v]
  have hv : Matrix.vecCons u (fun _ : Fin 1 => v) = ![u,v] := by
    funext j
    fin_cases j
    · rfl
    · rfl
  exact congrArg A hv

theorem hw12ActualAltTwoAsPairingL_skew (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    hw12ActualAltTwoAsPairingL E A u v = -hw12ActualAltTwoAsPairingL E A v u := by
  rw [hw12ActualAltTwoAsPairingL_eval, hw12ActualAltTwoAsPairingL_eval]
  have ht : (![u,v] : Fin 2 → E) = ![v,u] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j
    fin_cases j
    · rfl
    · rfl
  rw [ht]
  exact A.toAlternatingMap.map_swap ![v,u] (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)

theorem hw12ActualAltTwoAsPairingL_pullback (A : E [⋀^Fin 2]→L[ℝ] ℝ) (D : E →L[ℝ] E) :
    hw12ActualAltTwoAsPairingL E (A.compContinuousLinearMap D) =
      (hw12ActualAltTwoAsPairingL E A).bilinearComp D D := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change hw12ActualAltTwoAsPairingL E (A.compContinuousLinearMap D) u v =
    hw12ActualAltTwoAsPairingL E A (D u) (D v)
  rw [hw12ActualAltTwoAsPairingL_eval, hw12ActualAltTwoAsPairingL_eval, compContinuousLinearMap_apply]
  have hv : D ∘ (![u,v] : Fin 2 → E) = ![D u,D v] := by
    funext j
    fin_cases j
    · rfl
    · rfl
  exact congrArg A hv

theorem hw12ActualAltTwoAsPairingL_cyclic_exterior
    (A : E → E [⋀^Fin 2]→L[ℝ] ℝ) (z u v w : E) (hA : DifferentiableAt ℝ A z) :
    chartCyclicExterior (fun y => hw12ActualAltTwoAsPairingL E (A y)) z u v w =
      alternatizeUncurryFin (fderiv ℝ A z) ![u,v,w] := by
  let L : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] RealPairing E := hw12ActualAltTwoAsPairingL E
  have hL : HasFDerivAt (L : (E [⋀^Fin 2]→L[ℝ] ℝ) → RealPairing E) L (A z) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
      (F := RealPairing E) (x := A z) L
  have hC : HasFDerivAt (fun y => L (A y)) (L.comp (fderiv ℝ A z)) z :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (G := RealPairing E) (f := A) (g := (L : (E [⋀^Fin 2]→L[ℝ] ℝ) → RealPairing E))
      z hL hA.hasFDerivAt
  have hD : fderiv ℝ (fun y => L (A y)) z = L.comp (fderiv ℝ A z) := hC.fderiv
  have h₀ : Fin.removeNth (0 : Fin 3) ![u,v,w] = ![v,w] := by
    funext j
    fin_cases j
    · rfl
    · rfl
  have h₁ : Fin.removeNth (1 : Fin 3) ![u,v,w] = ![u,w] := by
    funext j
    fin_cases j
    · rfl
    · rfl
  have h₂ : Fin.removeNth (2 : Fin 3) ![u,v,w] = ![u,v] := by
    funext j
    fin_cases j
    · rfl
    · rfl
  change chartCyclicExterior (fun y => L (A y)) z u v w = _
  rw [chartCyclicExterior, hD]
  change L (fderiv ℝ A z u) v w - L (fderiv ℝ A z v) u w +
    L (fderiv ℝ A z w) u v = _
  simp only [L, hw12ActualAltTwoAsPairingL_eval]
  rw [alternatizeUncurryFin_apply]
  change _ = ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
    (fderiv ℝ A z ((![u,v,w] : Fin 3 → E) i)) (i.removeNth ![u,v,w])
  have hw : (![u,v,w] : Fin 3 → E) (2 : Fin 3) = w := Matrix.cons_val_two u ![v,w]
  rw [Fin.sum_univ_three, h₀, h₁, h₂, hw]
  norm_num [sub_eq_add_neg]

end

#print axioms hw12ActualAltTwoAsPairingL
#print axioms hw12ActualAltTwoAsPairingL_eval
#print axioms hw12ActualAltTwoAsPairingL_skew
#print axioms hw12ActualAltTwoAsPairingL_pullback
#print axioms hw12ActualAltTwoAsPairingL_cyclic_exterior

end CannasHarness.Ch16HW12Log
