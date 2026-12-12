import CannasHarness.Chapter28MomentBaseClosed
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! Exact continuous-alternating/bilinear bridge for applying the checked
homotopy primitive to the actual local moment base form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28AlternatingPrimitiveBridge
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact bounded linear conversion of a continuous alternating two-form
into its continuous bilinear pairing. -/
def twoToBilin : (F [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
  let R := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ F (F [⋀^Fin 1]→L[ℝ] ℝ) (F →L[ℝ] ℝ)) R).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := F) (F := ℝ) (n := 1)).toContinuousLinearMap

@[simp] theorem twoToBilin_apply (A : F [⋀^Fin 2]→L[ℝ] ℝ) (u v : F) :
    twoToBilin A u v = A ![u,v] := by
  let Q := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F) (F := ℝ) (0 : Fin 1)
  have H := congrArg (fun B : F [⋀^Fin 1]→L[ℝ] ℝ ↦ B ![v]) (Q.apply_symm_apply (A.curryLeft u))
  exact H

theorem twoToBilin_skew (A : F [⋀^Fin 2]→L[ℝ] ℝ) (u v : F) :
    twoToBilin A u v = -twoToBilin A v u := by
  rw [twoToBilin_apply,twoToBilin_apply]
  have H := A.toAlternatingMap.map_swap (v := ![v,u]) (by decide : (0 : Fin 2) ≠ 1)
  have he : (![v,u] : Fin 2 → F) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i; fin_cases i <;> rfl
  change A ((![v,u] : Fin 2 → F) ∘ Equiv.swap 0 1) = -A ![v,u] at H
  rwa [he] at H

/-- Differentiation commutes with this actual bounded conversion. -/
theorem twoToBilin_fderiv (A : F → F [⋀^Fin 2]→L[ℝ] ℝ) {x : F}
    (hA : DifferentiableAt ℝ A x) (a b c : F) :
    fderiv ℝ (fun y ↦ twoToBilin (A y)) x a b c = (fderiv ℝ A x a) ![b,c] := by
  letI : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  have ht : HasFDerivAt (twoToBilin (F := F)) (twoToBilin (F := F)) (A x) :=
    (twoToBilin (F := F)).hasFDerivAt
  have H := (HasFDerivAt.comp (𝕜 := ℝ) (E := F) (F := F [⋀^Fin 2]→L[ℝ] ℝ)
    (G := F →L[ℝ] F →L[ℝ] ℝ) x ht hA.hasFDerivAt).fderiv
  exact (congrArg (fun T : F →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) ↦ T a b c) H).trans
    (twoToBilin_apply _ b c)

/-- Native exterior closedness gives exactly the cyclic bilinear
derivative equation required by the historical checked integral primitive. -/
theorem twoToBilin_closed_cyclic (A : F → F [⋀^Fin 2]→L[ℝ] ℝ) {x : F}
    (hA : DifferentiableAt ℝ A x) (hc : extDeriv A x = 0) (a b c : F) :
    fderiv ℝ (fun y ↦ twoToBilin (A y)) x a b c +
      fderiv ℝ (fun y ↦ twoToBilin (A y)) x b c a +
      fderiv ℝ (fun y ↦ twoToBilin (A y)) x c a b = 0 := by
  rw [twoToBilin_fderiv A hA,twoToBilin_fderiv A hA,twoToBilin_fderiv A hA]
  have H := congrArg (fun B : F [⋀^Fin 3]→L[ℝ] ℝ ↦ B ![a,b,c]) hc
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ A x) ![a,b,c] = 0 at H
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply] at H
  rw [Fin.sum_univ_three] at H
  have h0 : (0 : Fin 3).removeNth (![a,b,c] : Fin 3 → F) = ![b,c] := by ext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth (![a,b,c] : Fin 3 → F) = ![a,c] := by ext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth (![a,b,c] : Fin 3 → F) = ![a,b] := by ext i; fin_cases i <;> rfl
  simp only [h0,h1,h2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,pow_two,neg_one_mul,neg_neg,
    one_smul,neg_smul] at H
  change (fderiv ℝ A x a) ![b,c] + -(fderiv ℝ A x b) ![a,c] +
    (fderiv ℝ A x c) ![a,b] = 0 at H
  have hs := twoToBilin_skew (fderiv ℝ A x b) c a
  rw [twoToBilin_apply,twoToBilin_apply] at hs
  linarith

end CannasHarness.Chapter28AlternatingPrimitiveBridge
