import CannasHarness.CodexAIGCChapter27SmoothNormalCongruence
import CannasHarness.CodexAIGCChapter27QuadraticCoordinates

noncomputable section

attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

namespace CannasHarness.Chapter27SmoothQuadraticCoordinates

open Filter Set
open scoped Topology ContDiff
open Chapter27SmoothNormalCongruence Chapter27QuadraticCoordinates Chapter27SmoothLocalInverse

variable {K N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

local notation "Point" => K × N
local notation "Dual" => N →L[ℝ] ℝ
local notation "Forms" => N →L[ℝ] N →L[ℝ] ℝ
local notation "Op" => N →L[ℝ] N

/-- A smooth symmetric coefficient on an actual open set gives exact
quadratic coordinates, smooth in both directions on their whole domains. -/
theorem smooth_quadratic_coordinates_of_coefficient [CompleteSpace K] [CompleteSpace N]
    (f : Point → ℝ) (a : Point → Forms) (D : N ≃L[ℝ] Dual)
    (hD : ∀ x y, D x y = D y x) (h0 : a 0 = D.toContinuousLinearMap)
    (U : Set Point) (hU : IsOpen U) (hu : (0 : Point) ∈ U) (ha : ContDiffOn ℝ ∞ a U)
    (hsym : ∀ p ∈ U, ∀ x y, a p x y = a p y x)
    (hform : ∀ p ∈ U, f p - f 0 = a p p.2 p.2) :
    ∃ e : OpenPartialHomeomorph Point Point, (0 : Point) ∈ e.source ∧ e 0 = 0 ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ Point) 0 ∧
      ∀ p ∈ e.source, (e p).1 = p.1 ∧ f p - f 0 = D (e p).2 (e p).2 := by
  obtain ⟨B,V,hVo,hVD,hB0,hB,hV⟩ := smooth_local_congruence D hD
  let W := U ∩ a ⁻¹' V
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hAt := (ha p hp.1).continuousWithinAt.continuousAt (hU.mem_nhds hp.1)
    exact inter_mem (hU.mem_nhds hp.1) (hAt.tendsto (hVo.mem_nhds hp.2))
  have hw0 : (0 : Point) ∈ W := ⟨hu, by change a 0 ∈ V; rwa [h0]⟩
  let b : Point → Op := B ∘ a
  have hb : ContDiffOn ℝ ∞ b W := hB.comp (ha.mono inter_subset_left) (fun _ hp ↦ hp.2)
  have hb0 : b 0 = 1 := by change B (a 0) = 1; rwa [h0]
  let g : Point → Point := fun p => (p.1, b p p.2)
  have hg : ContDiffOn ℝ ∞ g W :=
    (ContinuousLinearMap.fst ℝ K N).contDiff.contDiffOn.prodMk
      (hb.clm_apply (ContinuousLinearMap.snd ℝ K N).contDiff.contDiffOn)
  have hd := coordinate_deriv_zero b
    ((hb.contDiffAt (hWo.mem_nhds hw0)).differentiableAt (by simp)) hb0
  obtain ⟨e,he0,heW,he,hs,ht⟩ := smooth_local_inverse g W hWo 0 hw0 hg
    (ContinuousLinearEquiv.refl ℝ Point) hd
  have he00 : e 0 = 0 := by rw [he]; change (0, b 0 0) = (0, 0); rw [map_zero]
  refine ⟨e,he0,he00,fun _ hp ↦ (heW hp).1,hs,ht,?_,?_⟩
  · rw [he]; exact hd
  · intro p hp
    obtain ⟨hU',hV'⟩ := heW hp
    rw [he]
    exact ⟨rfl,(hform p hU').trans (hV (a p) hV' (hsym p hU') p.2 p.2).symm⟩

end CannasHarness.Chapter27SmoothQuadraticCoordinates
