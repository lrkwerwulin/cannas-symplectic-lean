import CannasHarness.CodexAIGCChapter27NormalSquareRoot
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section

attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

namespace CannasHarness.Chapter27NormalCongruence

open Filter
open scoped Topology ContDiff
open Chapter27NormalSquareRoot

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

local notation "Dual" => N →L[ℝ] ℝ
local notation "Forms" => N →L[ℝ] N →L[ℝ] ℝ
local notation "Op" => N →L[ℝ] N

/-- Left composition with the inverse of the nondegenerate central form. -/
def relative (D : N ≃L[ℝ] Dual) : Forms →L[ℝ] Op :=
  ContinuousLinearMap.compL ℝ N Dual N D.symm.toContinuousLinearMap

/-- The adjoint for the fixed (possibly indefinite) symmetric form. -/
def adjoint (D : N ≃L[ℝ] Dual) : Op →L[ℝ] Op :=
  (relative D).comp
    ((ContinuousLinearMap.flipₗᵢ ℝ N N ℝ).toLinearIsometry.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ N N Dual D.toContinuousLinearMap))

theorem relative_pair (D : N ≃L[ℝ] Dual) (a : Forms) (x y : N) :
    D (relative D a x) y = a x y := by
  change D (D.symm (a x)) y = a x y
  rw [D.apply_symm_apply]

theorem adjoint_pair (D : N ≃L[ℝ] Dual) (u : Op) (x y : N) :
    D (adjoint D u x) y = D (u y) x := by
  -- Expose the two argument positions before cancelling the inverse.
  change D (D.symm ((D.toContinuousLinearMap.comp u).flip x)) y = _
  rw [D.apply_symm_apply]
  rfl

theorem eq_of_pair (D : N ≃L[ℝ] Dual) {u v : Op}
    (h : ∀ x y, D (u x) y = D (v x) y) : u = v := by
  apply ContinuousLinearMap.ext
  intro x
  apply D.injective
  exact ContinuousLinearMap.ext (h x)

theorem relative_center (D : N ≃L[ℝ] Dual) :
    relative D D.toContinuousLinearMap = 1 := by
  apply eq_of_pair D
  intro x y
  rw [relative_pair]
  rfl

theorem adjoint_relative (D : N ≃L[ℝ] Dual) (a : Forms)
    (ha : ∀ x y, a x y = a y x) : adjoint D (relative D a) = relative D a := by
  apply eq_of_pair D
  intro x y
  rw [adjoint_pair, relative_pair, relative_pair, ha y x]

theorem adjoint_one (D : N ≃L[ℝ] Dual) (hD : ∀ x y, D x y = D y x) :
    adjoint D 1 = 1 := by
  apply eq_of_pair D
  intro x y
  rw [adjoint_pair]
  exact hD y x

theorem adjoint_square (D : N ≃L[ℝ] Dual) (hD : ∀ x y, D x y = D y x) (u : Op) :
    adjoint D (square u) = square (adjoint D u) := by
  apply eq_of_pair D
  intro x y
  rw [adjoint_pair]
  change D (u (u y)) x = D (adjoint D u (adjoint D u x)) y
  rw [adjoint_pair, hD (u y) (adjoint D u x), adjoint_pair]

/-- Smooth congruence near a fixed nondegenerate symmetric form. No positive
definiteness is used. The resulting operator is the identity at the center. -/
theorem local_congruence [CompleteSpace N] (D : N ≃L[ℝ] Dual)
    (hD : ∀ x y, D x y = D y x) :
    ∃ B : Forms → Op, B D.toContinuousLinearMap = 1 ∧
      ContDiffAt ℝ ∞ B D.toContinuousLinearMap ∧
      ∀ᶠ a in 𝓝 (D.toContinuousLinearMap : Forms), (∀ x y, a x y = a y x) →
        ∀ x y, D (B a x) (B a y) = a x y := by
  obtain ⟨root, hroot, hsmooth, hnear⟩ := local_square_root (adjoint D)
    (adjoint D).continuous.continuousAt (adjoint_one D hD) (adjoint_square D hD)
  refine ⟨root ∘ relative D, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, relative_center D] using hroot
  · have h : ContDiffAt ℝ ∞ root (relative D D.toContinuousLinearMap) := by
      simpa only [relative_center D] using hsmooth
    letI : NormedAddCommGroup Forms := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ Forms := ContinuousLinearMap.toNormedSpace
    letI : NormedAddCommGroup Op := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ Op := ContinuousLinearMap.toNormedSpace
    have hr : ContDiff ℝ ∞ ((relative D : Forms →L[ℝ] Op) : Forms → Op) :=
      ContinuousLinearMap.contDiff (relative D)
    exact h.comp _ hr.contDiffAt
  · have ht := (relative D).continuous.continuousAt (x := D.toContinuousLinearMap)
    have hN := ht.tendsto.eventually (by simpa only [relative_center D] using hnear)
    filter_upwards [hN] with a ha hSym x y
    have hAdj := ha.2 (adjoint_relative D a hSym)
    change D (root (relative D a) x) (root (relative D a) y) = a x y
    calc
      _ = D (adjoint D (root (relative D a)) (root (relative D a) x)) y := by
        rw [adjoint_pair]
        exact hD _ _
      _ = D (square (root (relative D a)) x) y := by rw [hAdj]; rfl
      _ = a x y := by rw [ha.1, relative_pair]

end CannasHarness.Chapter27NormalCongruence
