import CannasHarness.CodexAIGCChapter29NativeHirzebruchPivotReadReduction

/-! The exact four affine pivots of the literal quotient, as
Mathlib open partial homeomorphisms. Their inverses are the already
verified representatives' literal orbit classes. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

open scoped Manifold ContDiff Topology
open Topology Set
open CannasHarness.Smooth CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology
local notation "CP₁" => HopfProjective 1

private def hirzPivotEmbeddingViaBundle (n : ℕ) (i j : Fin 2) :
    HirzPivotParams → HirzQuotient n :=
  (Subtype.val : hirzBundleOpen n i → HirzQuotient n) ∘
    (hirzBundleTrivialization n i).symm ∘
    (Prod.map id (Subtype.val : hopfAffineDomain 1 j → CP₁)) ∘
    ((hopfAffineChart 1 i).prodCongr (hopfAffineChart 1 j)).symm

theorem hirzPivotClass_isOpenEmbedding (n : ℕ) (i j : Fin 2) :
    IsOpenEmbedding (hirzPivotClass n i j) := by
  have h₁ : IsOpenEmbedding (Subtype.val : hirzBundleOpen n i → HirzQuotient n) :=
    (hirzBundleOpen_isOpen n i).isOpenEmbedding_subtypeVal
  have h₂ : IsOpenEmbedding ((hirzBundleTrivialization n i).symm :
      hopfAffineDomain 1 i × CP₁ → hirzBundleOpen n i) :=
    (hirzBundleTrivialization n i).symm.isOpenEmbedding
  have h₃ : IsOpenEmbedding (Prod.map (id : hopfAffineDomain 1 i → hopfAffineDomain 1 i)
      (Subtype.val : hopfAffineDomain 1 j → CP₁)) :=
    (IsOpenEmbedding.id).prodMap ((hopfAffineDomain_open 1 j).isOpenEmbedding_subtypeVal)
  have h₄ : IsOpenEmbedding
      (((hopfAffineChart 1 i).prodCongr (hopfAffineChart 1 j)).symm :
        HirzPivotParams → hopfAffineDomain 1 i × hopfAffineDomain 1 j) :=
    ((hopfAffineChart 1 i).prodCongr (hopfAffineChart 1 j)).symm.isOpenEmbedding
  have h : IsOpenEmbedding (hirzPivotEmbeddingViaBundle n i j) :=
    h₁.comp (h₂.comp (h₃.comp h₄))
  have he : hirzPivotClass n i j = hirzPivotEmbeddingViaBundle n i j :=
    funext (hirzPivotLevel_class n i j)
  rw [he]
  exact h

/-- The chart tests the exact actual base and untwisted fiber
pivots, with no change of the quotient topology. -/
def hirzPivotChart (n : ℕ) (i j : Fin 2) :
    OpenPartialHomeomorph (HirzQuotient n) HirzPivotParams :=
  ((hirzPivotClass_isOpenEmbedding n i j).toOpenPartialHomeomorph (hirzPivotClass n i j)).symm

theorem hirzPivotChart_source (n : ℕ) (i j : Fin 2) :
    (hirzPivotChart n i j).source = range (hirzPivotClass n i j) := by
  unfold hirzPivotChart
  exact (hirzPivotClass_isOpenEmbedding n i j).toOpenPartialHomeomorph_target _

theorem hirzPivotChart_target (n : ℕ) (i j : Fin 2) :
    (hirzPivotChart n i j).target = univ := by
  unfold hirzPivotChart
  exact (hirzPivotClass_isOpenEmbedding n i j).toOpenPartialHomeomorph_source _

@[simp] theorem hirzPivotChart_symm (n : ℕ) (i j : Fin 2) :
    ((hirzPivotChart n i j).symm : HirzPivotParams → HirzQuotient n) = hirzPivotClass n i j := by
  unfold hirzPivotChart
  rw [OpenPartialHomeomorph.symm_symm]
  exact (hirzPivotClass_isOpenEmbedding n i j).toOpenPartialHomeomorph_apply _

theorem hirzPivotClass_base_mem (n : ℕ) (i j : Fin 2) (u : HirzPivotParams) :
    hirzPivotClass n i j u ∈ hirzBundleOpen n i := by
  change hirzClass n (hirzPivotLevel n i j u) ∈ hirzBundleOpen n i
  rw [hirzPivotLevel_class]
  exact (hirzBundleBack n i (hirzPivotBase i u.1,hopfFromAffine 1 j u.2)).property

theorem hirzPivotClass_bundle_coords (n : ℕ) (i j : Fin 2) (u : HirzPivotParams) :
    hirzBundleTrivialization n i ⟨hirzPivotClass n i j u,hirzPivotClass_base_mem n i j u⟩ =
      (hirzPivotBase i u.1,hopfFromAffine 1 j u.2) := by
  let p := (hirzPivotBase i u.1,hopfFromAffine 1 j u.2)
  have h : (⟨hirzPivotClass n i j u,hirzPivotClass_base_mem n i j u⟩ : hirzBundleOpen n i) =
    (hirzBundleTrivialization n i).symm p := Subtype.ext (hirzPivotLevel_class n i j u)
  rw [h,Homeomorph.apply_symm_apply]

theorem hirzPivotChart_source_base (n : ℕ) (i j : Fin 2) (q : HirzQuotient n)
    (h : q ∈ (hirzPivotChart n i j).source) : q ∈ hirzBundleOpen n i := by
  rw [hirzPivotChart_source] at h
  obtain ⟨u,rfl⟩ := h
  exact hirzPivotClass_base_mem n i j u

theorem hirzPivotChart_source_fiber (n : ℕ) (i j : Fin 2) (q : HirzQuotient n)
    (h : q ∈ (hirzPivotChart n i j).source) :
    (hirzBundleTrivialization n i ⟨q,hirzPivotChart_source_base n i j q h⟩).2 ∈ hopfAffineDomain 1 j := by
  have h' := h
  rw [hirzPivotChart_source] at h'
  obtain ⟨u,rfl⟩ := h'
  rw [hirzPivotClass_bundle_coords]
  exact hopfFromAffine_mem 1 j u.2

theorem hirzPivotChart_read (n : ℕ) (i j : Fin 2) (q : HirzQuotient n)
    (h : q ∈ (hirzPivotChart n i j).source) :
    let b := hirzBundleTrivialization n i ⟨q,hirzPivotChart_source_base n i j q h⟩
    hirzPivotChart n i j q =
      (hopfAffineCoordinates 1 i b.1.val,hopfAffineCoordinates 1 j b.2) := by
  have h' := h
  rw [hirzPivotChart_source] at h'
  obtain ⟨u,rfl⟩ := h'
  dsimp only
  rw [hirzPivotClass_bundle_coords]
  have h₀ := (hirzPivotChart n i j).right_inv
    (show u ∈ (hirzPivotChart n i j).target by rw [hirzPivotChart_target]; exact mem_univ _)
  rw [hirzPivotChart_symm] at h₀
  rw [h₀]
  change u = (hopfAffineCoordinates 1 i (hopfFromAffine 1 i u.1),
      hopfAffineCoordinates 1 j (hopfFromAffine 1 j u.2))
  rw [hopfAffineCoordinates_fromAffine,hopfAffineCoordinates_fromAffine]

/-- Both projective factors choose their own genuine nonzero
homogeneous pivot, and these four sources cover the original quotient. -/
theorem hirzPivotCharts_cover (n : ℕ) (q : HirzQuotient n) :
    ∃ ij : Fin 2 × Fin 2, q ∈ (hirzPivotChart n ij.1 ij.2).source := by
  obtain ⟨i,hi⟩ := hopfAffineDomains_cover 1 (hirzBase n q)
  let a : hirzBundleOpen n i := ⟨q,hi⟩
  let b := hirzBundleTrivialization n i a
  obtain ⟨j,hj⟩ := hopfAffineDomains_cover 1 b.2
  refine ⟨(i,j),?_⟩
  rw [hirzPivotChart_source]
  let u : HirzPivotParams := (hopfAffineCoordinates 1 i b.1.val,hopfAffineCoordinates 1 j b.2)
  refine ⟨u,?_⟩
  have h₁ : hirzPivotBase i u.1 = b.1 := Subtype.ext
    (hopfFromAffine_affineCoordinates 1 i b.1.val b.1.property)
  have h₂ : hopfFromAffine 1 j u.2 = b.2 := hopfFromAffine_affineCoordinates 1 j b.2 hj
  change hirzClass n (hirzPivotLevel n i j u) = _
  rw [hirzPivotLevel_class,h₁,h₂]
  exact congrArg Subtype.val ((hirzBundleTrivialization n i).symm_apply_apply a)

end CannasHarness.Delzant.Ch29Hirzebruch
