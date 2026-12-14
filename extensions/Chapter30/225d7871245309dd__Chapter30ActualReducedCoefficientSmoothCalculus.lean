import CannasHarness.Chapter30ActualMarkedHamiltonianRadicalAlgebra
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A degree-two analytic support lemma for the actual quotient tensors.
Smoothness is in the normed space of genuine alternating maps. We
factor the map through continuously curried bilinear coefficients and
a bounded normalized alternatization, rather than infer smoothness
from evaluations without a topology on the tensor space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open ContinuousAlternatingMap ContinuousLinearMap
open scoped ContDiff

variable {D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "Alt1" E:arg => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "Alt2" E:arg => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Bilin" E:arg => (E →L[ℝ] (E →L[ℝ] ℝ))

private def twoToBilin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Alt2 E) →L[ℝ] (Bilin E) :=
  let U : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Alt1 E := ofSubsingletonLIE (0:Fin 1)
  ((compL ℝ E (Alt1 E) (E →L[ℝ] ℝ)) U.symm.toLinearIsometry.toContinuousLinearMap).comp
    (curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℝ) (n:=1)).toContinuousLinearMap

private theorem twoToBilin_apply_pair (T : Alt2 E) (u v : E) :
    twoToBilin E T u v = T ![u,v] :=
  book_two_tensor_left_contraction_apply T u v

private def bilinToTwo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Bilin E) →L[ℝ] (Alt2 E) :=
  let U : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Alt1 E := ofSubsingletonLIE (0:Fin 1)
  (1/2 : ℝ) • ((alternatizeUncurryFinCLM (n:=1) ℝ E ℝ).comp
    ((compL ℝ E (E →L[ℝ] ℝ) (Alt1 E)) U.toLinearIsometry.toContinuousLinearMap))

private theorem bilinToTwo_twoToBilin (T : Alt2 E) :
    bilinToTwo E (twoToBilin E T) = T := by
  let U : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Alt1 E := ofSubsingletonLIE (0:Fin 1)
  have hU : U.toLinearIsometry.toContinuousLinearMap.comp (twoToBilin E T) = T.curryLeft (n:=1) := by
    apply ContinuousLinearMap.ext
    intro u
    change U (U.symm (T.curryLeft (n:=1) u)) = T.curryLeft (n:=1) u
    exact U.apply_symm_apply _
  change (1/2 : ℝ) • alternatizeUncurryFinCLM ℝ E ℝ
    (U.toLinearIsometry.toContinuousLinearMap.comp (twoToBilin E T)) = T
  rw [hU,alternatizeUncurryFinCLM_apply,alternatizeUncurryFin_curryLeft]
  change (1/2 : ℝ) • ((2 : ℕ) • T) = T
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

/-- Smoothness of the real chart coefficient composed with the
genuine two copies of the variable coordinate jet. The output is
the full normed alternating map, not a scalarwise assertion. -/
theorem book_actual_reduced_coeff_pullback_contDiffAt
    {A : D → Alt2 F} {L : D → E →L[ℝ] F} {x : D}
    (hA : ContDiffAt ℝ ∞ A x) (hL : ContDiffAt ℝ ∞ L x) :
    ContDiffAt ℝ ∞ (fun y => (A y).compContinuousLinearMap (L y)) x := by
  let pre : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (compL ℝ E F ℝ).flip
  let B : D → Bilin E := fun y => (pre (L y)).comp ((twoToBilin F (A y)).comp (L y))
  have hPre : ContDiff ℝ ∞ (fun T : E →L[ℝ] F => pre T) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=E →L[ℝ] F) (F:=(F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) pre
  have h₁ : ContDiffAt ℝ ∞ (fun y => pre (L y)) x := hPre.contDiffAt.comp x hL
  have hConv : ContDiff ℝ ∞ (fun T : Alt2 F => twoToBilin F T) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Alt2 F) (F:=Bilin F) (twoToBilin F)
  have h₂ : ContDiffAt ℝ ∞ (fun y => twoToBilin F (A y)) x := hConv.contDiffAt.comp x hA
  have h₃ : ContDiffAt ℝ ∞ (fun y => (twoToBilin F (A y)).comp (L y)) x := h₂.clm_comp hL
  have hB : ContDiffAt ℝ ∞ B x := h₁.clm_comp h₃
  have hEq (y : D) : B y = twoToBilin E ((A y).compContinuousLinearMap (L y)) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change twoToBilin F (A y) (L y u) (L y v) =
      twoToBilin E ((A y).compContinuousLinearMap (L y)) u v
    rw [twoToBilin_apply_pair,twoToBilin_apply_pair]
    apply congrArg (A y)
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have h : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  have hf : (fun y => bilinToTwo E (B y)) = fun y => (A y).compContinuousLinearMap (L y) := by
    funext y
    rw [hEq,bilinToTwo_twoToBilin]
  rw [← hf]
  have hPack : ContDiff ℝ ∞ (fun T : Bilin E => bilinToTwo E T) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Bilin E) (F:=Alt2 E) (bilinToTwo E)
  exact hPack.contDiffAt.comp x hB

end Cannas.ActualBookNearbyFree
