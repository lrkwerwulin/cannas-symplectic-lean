import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06AlternatingPullbackSmooth
variable {X D E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every-degree smooth tensor pullback with both form and linear map
varying. Currying and actual alternation reconstruct the native output;
no alternating-tensor smoothness is assumed as an extra premise. -/
theorem tensor_pullback_smoothOn {S : Set X} :
    ∀ (k : ℕ) (A : X → E [⋀^Fin k]→L[ℝ] ℝ) (L : X → D →L[ℝ] E),
      ContDiffOn ℝ ∞ A S → ContDiffOn ℝ ∞ L S →
      ContDiffOn ℝ ∞ (fun x => (A x).compContinuousLinearMap (L x)) S := by
  intro k
  induction k with
  | zero =>
    intro A L hA _
    let C := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ D ℝ (Fin 0)
    have h := C.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((ContinuousAlternatingMap.apply ℝ E ℝ (![] : Fin 0 → E)).contDiff.comp_contDiffOn hA)
    apply h.congr
    intro x _
    apply ContinuousAlternatingMap.ext
    intro vs
    symm
    change A x (![] : Fin 0 → E)=A x (L x ∘ vs)
    exact congrArg (A x) (Subsingleton.elim _ _)
  | succ k ih =>
    intro A L hA hL
    let B : X → D [⋀^Fin (k+1)]→L[ℝ] ℝ := fun x => (A x).compContinuousLinearMap (L x)
    let C : X → D →L[ℝ] D [⋀^Fin k]→L[ℝ] ℝ := fun x => (B x).curryLeft
    have hC : ContDiffOn ℝ ∞ C S := by
      apply contDiffOn_clm_apply.mpr
      intro v
      letI : NormedAddCommGroup (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedAddCommGroup
      let R : (E [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) :=
        ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
      have hR : ContDiff ℝ ∞ R :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ)
          (E := E [⋀^Fin (k+1)]→L[ℝ] ℝ) (F := E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) R
      have hAC : ContDiffOn ℝ ∞ (fun x => (A x).curryLeft) S :=
        hR.comp_contDiffOn hA
      have hAv : ContDiffOn ℝ ∞ (fun x => (A x).curryLeft (L x v)) S :=
        hAC.clm_apply (hL.clm_apply contDiffOn_const)
      have H := ih (fun x => (A x).curryLeft (L x v)) L hAv hL
      apply H.congr
      intro x _
      exact ContinuousAlternatingMap.curryLeft_compContinuousLinearMap (A x) (L x) v
    have H := ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ D ℝ).contDiff.comp_contDiffOn hC).const_smul
      ((k+1 : ℝ)⁻¹)
    apply H.congr
    intro x _
    symm
    change (k+1 : ℝ)⁻¹ • ContinuousAlternatingMap.alternatizeUncurryFin (B x).curryLeft=B x
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul,Nat.cast_add,Nat.cast_one,inv_mul_cancel₀ (by positivity : (k+1 : ℝ)≠0),one_smul]


/-- The variable tensor-pullback operation itself is globally C∞ for
a finite-dimensional source tangent model. -/
theorem tensor_pullback_smooth (k : ℕ) :
    ContDiff ℝ ∞
      (fun q : (E [⋀^Fin k]→L[ℝ] ℝ) × (D →L[ℝ] E) => q.1.compContinuousLinearMap q.2) := by
  rw [← contDiffOn_univ]
  exact tensor_pullback_smoothOn k Prod.fst Prod.snd contDiffOn_fst contDiffOn_snd

#print axioms tensor_pullback_smooth

#print axioms tensor_pullback_smoothOn
end CannasHarness.Smooth.Ch06AlternatingPullbackSmooth
