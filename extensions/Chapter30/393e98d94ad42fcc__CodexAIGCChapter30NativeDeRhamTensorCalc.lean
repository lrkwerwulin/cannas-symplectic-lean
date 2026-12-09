import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalSplitting
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness of full pullback operators on continuous alternating tensors,
proved degree by degree with the normalized left inverse to currying. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 5

noncomputable section

open scoped ContDiff
open ContinuousAlternatingMap ContinuousLinearMap

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section SmoothTensor

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

private def curryTensor (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] (k : ℕ) :
    NativeAlt G (k+1) →L[ℝ] G →L[ℝ] NativeAlt G k :=
  curryLeftLI.toContinuousLinearMap

private def uncurryTensor (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] (k : ℕ) :
    (G →L[ℝ] NativeAlt G k) →L[ℝ] NativeAlt G (k+1) :=
  ((k+1 : ℕ) : ℝ)⁻¹ • alternatizeUncurryFinCLM ℝ G ℝ

private theorem uncurryTensor_curryTensor (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (a : NativeAlt G (k+1)) : uncurryTensor G k (curryTensor G k a) = a := by
  change ((k+1 : ℕ) : ℝ)⁻¹ • alternatizeUncurryFin a.curryLeft = a
  rw [alternatizeUncurryFin_curryLeft, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_smul]

private def pullbackOperator (k : ℕ) (L : E →L[ℝ] F) : NativeAlt F k →L[ℝ] NativeAlt E k :=
  compContinuousLinearMapCLM L

private theorem pullbackOperator_succ (k : ℕ) (L : E →L[ℝ] F) :
    pullbackOperator (k+1) L =
      (uncurryTensor E k).comp ((pullbackOperator k L).postcomp E) ∘L
        (L.precomp (NativeAlt F k)) ∘L curryTensor F k := by
  ext1 a
  have h : curryTensor E k (pullbackOperator (k+1) L a) =
      (pullbackOperator k L).comp (a.curryLeft.comp L) := by
    ext1 x
    exact curryLeft_compContinuousLinearMap a L x
  change pullbackOperator (k+1) L a =
      uncurryTensor E k ((pullbackOperator k L).comp (a.curryLeft.comp L))
  rw [← h, uncurryTensor_curryTensor]

/-- The actual operator pulling back alternating covariant tensors depends
smoothly on the linear tangent map in every degree. -/
theorem pullbackOperator_contDiff (k : ℕ) :
    ContDiff ℝ ∞ (pullbackOperator (E := E) (F := F) k) := by
  induction k with
  | zero =>
    have h : pullbackOperator (E := E) (F := F) 0 =
        fun _ => pullbackOperator (E := E) (F := F) 0 0 := by
      funext L
      ext1 a
      ext v
      change a (fun i => L (v i)) = a (fun i => (0 : E →L[ℝ] F) (v i))
      congr 1
      exact funext (fun i => i.elim0)
    rw [h]
    exact contDiff_const
  | succ k ih =>
    have h : pullbackOperator (E := E) (F := F) (k+1) =
        (fun L => (uncurryTensor E k).comp ((pullbackOperator k L).postcomp E) ∘L
          (L.precomp (NativeAlt F k)) ∘L curryTensor F k) :=
      funext (pullbackOperator_succ k)
    rw [h]
    let P : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] (NativeAlt F k)) →L[ℝ] E →L[ℝ] (NativeAlt F k) := (compL ℝ E F (NativeAlt F k)).flip
    have hpre : ContDiff ℝ ∞ (fun L : E →L[ℝ] F => (L.precomp (NativeAlt F k) : (F →L[ℝ] NativeAlt F k) →L[ℝ] E →L[ℝ] NativeAlt F k)) := by
      have he : (fun L : E →L[ℝ] F => (L.precomp (NativeAlt F k) : (F →L[ℝ] NativeAlt F k) →L[ℝ] E →L[ℝ] NativeAlt F k)) = P := by
        funext L
        ext1 g
        rfl
      rw [he]
      exact P.contDiff
    have hpost : ContDiff ℝ ∞ (fun L : E →L[ℝ] F => (pullbackOperator k L).postcomp E) :=
      (compL ℝ E (NativeAlt F k) (NativeAlt E k)).contDiff.comp ih
    have hl := (contDiff_const (c := uncurryTensor E k)).clm_comp hpost
    have hr := hpre.clm_comp (contDiff_const (c := curryTensor F k))
    exact hl.clm_comp hr

theorem tensorPullback_smoothAt {k : ℕ} {A : X → NativeAlt F k} {L : X → E →L[ℝ] F} {x : X}
    (hA : ContDiffAt ℝ ∞ A x) (hL : ContDiffAt ℝ ∞ L x) :
    ContDiffAt ℝ ∞ (fun y => (A y).compContinuousLinearMap (L y)) x := by
  have hc := (pullbackOperator_contDiff (E := E) (F := F) k).contDiffAt.comp x hL
  exact hc.clm_apply hA

end SmoothTensor

end CannasHarness.Smooth.Ch30CartanPrincipal
