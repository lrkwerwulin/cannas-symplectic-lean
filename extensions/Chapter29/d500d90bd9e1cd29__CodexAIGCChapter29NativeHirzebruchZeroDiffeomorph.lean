import CannasHarness.CodexAIGCChapter29NativeHirzebruchZeroProduct
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The n=0 product identification is a true diffeomorphism for
the original installed quotient and the already checked real
smooth structures of the two genuine projective lines. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth

local notation "CP₁" => HopfProjective 1
local notation "Iₕ" => 𝓘(ℝ,HopfAffine 1)
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "I₂" => ModelWithCorners.prod Iₕ Iₕ

theorem hirzHopfFromAffine_contMDiff (i : Fin 2) :
    ContMDiff Iₕ Iₕ ∞ (hopfFromAffine 1 i) := by
  have hm : hopfProjectivePartialChart 1 i ∈ atlas (HopfAffine 1) CP₁ := ⟨i,rfl⟩
  have h := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := Iₕ) (n := ∞) hm)
  change ContMDiffOn Iₕ Iₕ ∞ (hopfFromAffine 1 i) univ at h
  exact contMDiffOn_univ.mp h

theorem hirzZeroProductHomeomorph_contMDiff :
    ContMDiff Iₚ I₂ ∞ hirzZeroProductHomeomorph := by
  intro q
  obtain ⟨⟨i,j⟩,hq⟩ := hirzPivotCharts_cover 0 q
  let e := hirzPivotChart 0 i j
  let f : HirzPivotParams → CP₁ × CP₁ :=
    fun u ↦ (hopfFromAffine 1 i u.1,hopfFromAffine 1 j u.2)
  have hf : ContMDiff Iₚ I₂ ∞ f :=
    ((hirzHopfFromAffine_contMDiff i).comp contDiff_fst.contMDiff).prodMk
      ((hirzHopfFromAffine_contMDiff j).comp contDiff_snd.contMDiff)
  have he : ContMDiffAt Iₚ Iₚ ∞ e q :=
    (hirzPivotChart_contMDiffOn 0 i j _ hq).contMDiffAt (e.open_source.mem_nhds hq)
  apply ((hf.contMDiffAt (x := e q)).comp q he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hq] with q' hq'
  have h := e.left_inv hq'
  change (hirzPivotChart 0 i j).symm (e q') = _ at h
  rw [hirzPivotChart_symm] at h
  change hirzZeroProductHomeomorph q' = f (e q')
  calc
    _ = hirzZeroProductHomeomorph (hirzPivotClass 0 i j (e q')) :=
      congrArg hirzZeroProductHomeomorph h.symm
    _ = _ := hirzZeroProductHomeomorph_pivot i j (e q')

theorem hirzZeroProductHomeomorph_symm_contMDiff :
    ContMDiff I₂ Iₚ ∞ hirzZeroProductHomeomorph.symm := by
  intro q
  obtain ⟨i,hi⟩ := hopfAffineDomains_cover 1 q.1
  obtain ⟨j,hj⟩ := hopfAffineDomains_cover 1 q.2
  let f : CP₁ × CP₁ → HirzPivotParams :=
    fun z ↦ (hopfAffineCoordinates 1 i z.1,hopfAffineCoordinates 1 j z.2)
  have h₁ := (hirzHopfAffineCoords_contMDiffOn i _ hi).contMDiffAt
    ((hopfAffineDomain_open 1 i).mem_nhds hi)
  have h₂ := (hirzHopfAffineCoords_contMDiffOn j _ hj).contMDiffAt
    ((hopfAffineDomain_open 1 j).mem_nhds hj)
  have hf : ContMDiffAt I₂ Iₚ ∞ f q :=
    (h₁.comp q contMDiffAt_fst).prodMk_space (h₂.comp q contMDiffAt_snd)
  apply ((hirzPivotClass_contMDiff 0 i j).contMDiffAt.comp q hf).congr_of_eventuallyEq
  have hn₁ : ∀ᶠ z : CP₁ × CP₁ in 𝓝 q, z.1 ∈ hopfAffineDomain 1 i :=
    continuous_fst.continuousAt.eventually_mem ((hopfAffineDomain_open 1 i).mem_nhds hi)
  have hn₂ : ∀ᶠ z : CP₁ × CP₁ in 𝓝 q, z.2 ∈ hopfAffineDomain 1 j :=
    continuous_snd.continuousAt.eventually_mem ((hopfAffineDomain_open 1 j).mem_nhds hj)
  filter_upwards [hn₁,hn₂] with z hz₁ hz₂
  change hirzZeroProductHomeomorph.symm z = hirzPivotClass 0 i j (f z)
  apply hirzZeroProductHomeomorph.injective
  rw [Homeomorph.apply_symm_apply,hirzZeroProductHomeomorph_pivot]
  apply Prod.ext
  · exact (hopfFromAffine_affineCoordinates 1 i z.1 hz₁).symm
  · exact (hopfFromAffine_affineCoordinates 1 j z.2 hz₂).symm

/-- Actual n=0 identification from Homework 22.3(a), not an
application of an assumed Delzant classification. -/
def hirzZeroProductDiffeomorph : HirzQuotient 0 ≃ₘ⟮Iₚ,I₂⟯ (CP₁ × CP₁) where
  toEquiv := hirzZeroProductHomeomorph.toEquiv
  contMDiff_toFun := hirzZeroProductHomeomorph_contMDiff
  contMDiff_invFun := hirzZeroProductHomeomorph_symm_contMDiff

end CannasHarness.Delzant.Ch29Hirzebruch
