import CannasHarness.CodexAIGCChapter27SmoothSquareRoot
import CannasHarness.CodexAIGCChapter27NormalCongruence

noncomputable section

attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

namespace CannasHarness.Chapter27SmoothNormalCongruence

open Filter Set
open scoped Topology ContDiff
open Chapter27NormalSquareRoot Chapter27SmoothSquareRoot Chapter27NormalCongruence

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]

local notation "Dual" => N →L[ℝ] ℝ
local notation "Forms" => N →L[ℝ] N →L[ℝ] ℝ
local notation "Op" => N →L[ℝ] N

/-- Exact congruence with the central symmetric bilinear form throughout
one open set, using an operator field smooth on that set. -/
theorem smooth_local_congruence (D : N ≃L[ℝ] Dual) (hD : ∀ x y, D x y = D y x) :
    ∃ (B : Forms → Op) (U : Set Forms), IsOpen U ∧ (D.toContinuousLinearMap : Forms) ∈ U ∧
      B D.toContinuousLinearMap = 1 ∧ ContDiffOn ℝ ∞ B U ∧
      ∀ a ∈ U, (∀ x y, a x y = a y x) → ∀ x y, D (B a x) (B a y) = a x y := by
  obtain ⟨root,V,hVo,hV1,hroot,hsmooth,hnear⟩ :=
    smooth_local_square_root (adjoint D) (adjoint D).continuous.continuousAt
      (adjoint_one D hD) (adjoint_square D hD)
  let U : Set Forms := relative D ⁻¹' V
  have hDo : IsOpen U := hVo.preimage (relative D).continuous
  have hDmem : (D.toContinuousLinearMap : Forms) ∈ U := by
    change relative D D.toContinuousLinearMap ∈ V
    rwa [relative_center D]
  refine ⟨root ∘ relative D,U,hDo,hDmem,?_,?_,?_⟩
  · simpa only [Function.comp_apply, relative_center D] using hroot
  · letI : NormedAddCommGroup Forms := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ Forms := ContinuousLinearMap.toNormedSpace
    letI : NormedAddCommGroup Op := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ Op := ContinuousLinearMap.toNormedSpace
    have hr : ContDiff ℝ ∞ ((relative D : Forms →L[ℝ] Op) : Forms → Op) :=
      ContinuousLinearMap.contDiff (relative D)
    exact hsmooth.comp hr.contDiffOn (fun _ ha ↦ ha)
  · intro a ha hSym x y
    have hr := hnear (relative D a) ha
    have hAdj := hr.2 (adjoint_relative D a hSym)
    change D (root (relative D a) x) (root (relative D a) y) = a x y
    calc
      _ = D (adjoint D (root (relative D a)) (root (relative D a) x)) y := by
        rw [adjoint_pair]
        exact hD _ _
      _ = D (square (root (relative D a)) x) y := by rw [hAdj]; rfl
      _ = a x y := by rw [hr.1, relative_pair]

end CannasHarness.Chapter27SmoothNormalCongruence
