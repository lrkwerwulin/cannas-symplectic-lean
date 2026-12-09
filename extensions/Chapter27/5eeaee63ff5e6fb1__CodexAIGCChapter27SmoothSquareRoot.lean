import CannasHarness.CodexAIGCChapter27SmoothLocalInverse
import CannasHarness.CodexAIGCChapter27NormalSquareRoot

noncomputable section

namespace CannasHarness.Chapter27SmoothSquareRoot

open Filter Set
open scoped Topology ContDiff
open Chapter27SmoothLocalInverse Chapter27NormalSquareRoot

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The actual square root is smooth on a common open neighborhood of 1.
Pointwise self-adjointness follows from uniqueness near 1. -/
theorem smooth_local_square_root (adj : A → A) (hcont : ContinuousAt adj 1)
    (hadjOne : adj 1 = 1) (hadjSq : ∀ a, adj (square a) = square (adj a)) :
    ∃ (root : A → A) (V : Set A), IsOpen V ∧ (1 : A) ∈ V ∧
      root 1 = 1 ∧ ContDiffOn ℝ ∞ root V ∧
      ∀ a ∈ V, square (root a) = a ∧ (adj a = a → adj (root a) = root a) := by
  let d : A ≃L[ℝ] A :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := A) (Units.mk0 (2 : ℝ) (by norm_num))
  have hd : HasFDerivAt (square : A → A) (d : A →L[ℝ] A) 1 := square_deriv_one
  obtain ⟨e, hs, _, he, _, hsm⟩ :=
    smooth_local_inverse square Set.univ isOpen_univ (1 : A) (mem_univ _) square_smooth.contDiffOn d hd
  have h1 : e 1 = 1 := by rw [he]; exact one_mul _
  have ht : (1 : A) ∈ e.target := h1 ▸ e.map_source hs
  have hroot : e.symm 1 = 1 := by simpa only [h1] using e.left_inv hs
  have hn : ContinuousAt e.symm (1 : A) :=
    (hsm.contDiffAt (e.open_target.mem_nhds ht)).continuousAt
  have hc : ContinuousAt (adj ∘ e.symm) (1 : A) :=
    ContinuousAt.comp (by simpa only [hroot] using hcont) hn
  have hnear : {a : A | adj (e.symm a) ∈ e.source} ∈ 𝓝 (1 : A) := by
    apply hc.tendsto
    simpa only [Function.comp_apply, hroot, hadjOne] using e.open_source.mem_nhds hs
  obtain ⟨V,hV,hVo,hV1⟩ := mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht) hnear)
  refine ⟨e.symm,V,hVo,hV1,hroot,hsm.mono (fun a ha ↦ (hV ha).1),?_⟩
  intro a ha
  obtain ⟨ht',hs'⟩ := hV ha
  have hR : square (e.symm a) = a := by rw [← he]; exact e.right_inv ht'
  refine ⟨hR, fun hfix ↦ e.injOn hs' (e.map_target ht') ?_⟩
  rw [he, ← hadjSq, hR,hfix]

end CannasHarness.Chapter27SmoothSquareRoot
