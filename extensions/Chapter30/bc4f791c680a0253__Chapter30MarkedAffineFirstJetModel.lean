import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# The actual marked affine realization in adapted local coordinates

Unlike a base-preserving bundle map, this open-ambient model includes
the actual horizontal component of A(x)(0,v). Along the zero slice its
full derivative is A, not only the tangential or vertical differential.
-/

namespace Cannas.ActualCoisotropicAffine

open Set
open scoped ContDiff

variable {E N₀ N₁ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]

def markedAffineHorizontal : E × N₀ →L[ℝ] E × N₁ :=
  (ContinuousLinearMap.fst ℝ E N₀).prod 0

def markedAffineVertical : E × N₀ →L[ℝ] E × N₀ :=
  (0 : E × N₀ →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E N₀)

variable (A : E → (E × N₀) ≃L[ℝ] (E × N₁))

def markedAffineJet (q : E × N₀) : E × N₁ :=
  (q.1,0) + A q.1 (0,q.2)

theorem markedAffineJet_onZero (x : E) : markedAffineJet A (x,0) = (x,0) := by
  change (x,0) + A x (0 : E × N₀) = _
  rw [map_zero, add_zero]

theorem markedAffineJet_contDiffOn {U : Set E}
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : E × N₀ →L[ℝ] E × N₁)) U) :
    ContDiffOn ℝ ∞ (markedAffineJet A) ((Prod.fst : E × N₀ → E) ⁻¹' U) := by
  have hC := hA.comp (contDiff_fst.contDiffOn (s := (Prod.fst : E × N₀ → E) ⁻¹' U))
    (fun _ h => h)
  exact (markedAffineHorizontal (E := E) (N₀ := N₀) (N₁ := N₁)).contDiff.contDiffOn.add
    (hC.clm_apply (markedAffineVertical (E := E) (N₀ := N₀)).contDiff.contDiffOn)

theorem markedAffineJet_hasFDerivAt_zero (x : E)
    (hA : ContDiffAt ℝ ∞ (fun y => (A y : E × N₀ →L[ℝ] E × N₁)) x)
    (hMark : ∀ t : E, A x (t,0) = (t,0)) :
    HasFDerivAt (markedAffineJet A) (A x : E × N₀ →L[ℝ] E × N₁) (x,0) := by
  let H : E × N₀ →L[ℝ] E × N₁ := markedAffineHorizontal
  let V : E × N₀ →L[ℝ] E × N₀ := markedAffineVertical
  let C : E → (E × N₀ →L[ℝ] E × N₁) := fun y => A y
  have hC : ContDiffAt ℝ ∞ C x := hA
  have hCf : HasFDerivAt C (fderiv ℝ C x) x := (hC.differentiableAt (by simp)).hasFDerivAt
  have hFst : HasFDerivAt (fun q : E × N₀ => q.1) (ContinuousLinearMap.fst ℝ E N₀) (x,0) :=
    (ContinuousLinearMap.fst ℝ E N₀).hasFDerivAt
  have h' : HasFDerivAt (fun q : E × N₀ => C q.1)
      ((fderiv ℝ C x).comp (ContinuousLinearMap.fst ℝ E N₀)) (x,0) := by
    let hcomp := hCf.comp (x,0) hFst
    exact hcomp
  have h₀ : HasFDerivAt H H (x,0) := H.hasFDerivAt
  have hV : HasFDerivAt V V (x,0) := V.hasFDerivAt
  have hz : V (x,0) = 0 := rfl
  have hs : H + (A x : E × N₀ →L[ℝ] E × N₁).comp V = (A x : E × N₀ →L[ℝ] E × N₁) := by
    apply ContinuousLinearMap.ext
    intro q
    change (q.1,0) + A x (0,q.2) = A x q
    calc
      _ = A x (q.1,0) + A x (0,q.2) := by rw [hMark]
      _ = A x ((q.1,0) + (0,q.2)) := (map_add (A x) _ _).symm
      _ = A x q := by congr 1; ext <;> simp
  apply (h₀.add (h'.clm_apply hV)).congr_fderiv
  change H + ((A x : E × N₀ →L[ℝ] E × N₁).comp V +
    ((fderiv ℝ C x).comp (ContinuousLinearMap.fst ℝ E N₀)).flip (V (x,0))) = _
  rw [hz, map_zero, add_zero, hs]

/-- The full ambient two-tensor pullback, evaluated on the zero slice. -/
theorem markedAffineJet_twoForm_pullback_zero (x : E)
    (hA : ContDiffAt ℝ ∞ (fun y => (A y : E × N₀ →L[ℝ] E × N₁)) x)
    (hMark : ∀ t : E, A x (t,0) = (t,0))
    (ω₀ : E × N₀ → (E × N₀) [⋀^Fin 2]→L[ℝ] ℝ)
    (ω₁ : E × N₁ → (E × N₁) [⋀^Fin 2]→L[ℝ] ℝ)
    (hForm : (ω₁ (x,0)).compContinuousLinearMap (A x : E × N₀ →L[ℝ] E × N₁) = ω₀ (x,0)) :
    (ω₁ (markedAffineJet A (x,0))).compContinuousLinearMap
      (fderiv ℝ (markedAffineJet A) (x,0)) = ω₀ (x,0) := by
  rw [markedAffineJet_onZero, (markedAffineJet_hasFDerivAt_zero A x hA hMark).fderiv]
  exact hForm

end Cannas.ActualCoisotropicAffine
