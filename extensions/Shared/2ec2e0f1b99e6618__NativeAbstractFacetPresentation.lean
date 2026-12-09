import CannasHarness.NativeFacetDedup

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

variable {n : ℕ}

theorem nativeAbstractDelzant_vectorSpan_top {K : Set (Fin n → ℝ)} (hK : IsDelzant K) :
    vectorSpan ℝ K = ⊤ := by
  obtain ⟨⟨s,hs,rfl⟩,hb⟩ := hK
  let K := convexHull ℝ (s : Set (Fin n → ℝ))
  have hcompact : IsCompact K := s.finite_toSet.isCompact_convexHull ℝ
  have hnonempty : K.Nonempty := (Finset.coe_nonempty.mpr hs).mono (subset_convexHull ℝ _)
  obtain ⟨p,hp⟩ := hcompact.extremePoints_nonempty hnonempty
  obtain ⟨edges,b,he⟩ := hb p hp
  apply le_antisymm le_top
  rw [← nativeAbstractEdgeBasis_span b]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨q,t,hq,ht,heq⟩ := he i
  have hqK : q ∈ K := (edges i).property.1.2.1.1 hq
  have hqv := vsub_mem_vectorSpan ℝ hqK hp.1
  change q-p ∈ vectorSpan ℝ K at hqv
  rw [heq,add_sub_cancel_left] at hqv
  have h := (vectorSpan ℝ K).smul_mem t⁻¹ hqv
  rwa [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at h

/-- Finite, irredundant primitive integral facet presentation of the
actual polytope from Definition 28.1. The word facet here denotes a
nonempty codimension-one face. -/
theorem nativeAbstractDelzant_nonempty_facet_presentation {K : Set (Fin n → ℝ)}
    (hK : IsDelzant K) :
    ∃ (d : ℕ) (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ),
      K = halfspacePolytope v bounds ∧
      Function.Injective (fun i : Fin d ↦ {x ∈ K | dualProjection v x i = bounds i}) ∧
      (∀ F : Set (Fin n → ℝ), F ∈ range (fun i : Fin d ↦
          {x ∈ K | dualProjection v x i = bounds i}) ↔ IsFacet K F ∧ F.Nonempty) ∧
      (∀ (i : Fin d) (k : ℤ), (∃ u : Fin n → ℤ, v i = k • u) → k = 1 ∨ k = -1) := by
  classical
  have hfull := nativeAbstractDelzant_vectorSpan_top hK
  obtain ⟨d0,v0,c0,h0,_⟩ := nativeAbstractDelzant_fin_halfspaces hK
  obtain ⟨⟨s,hs,rfl⟩,hb⟩ := hK
  let K := convexHull ℝ (s : Set (Fin n → ℝ))
  let V := K.extremePoints ℝ
  have hV : V.Finite := s.finite_toSet.subset extremePoints_convexHull_subset
  letI : Fintype V := hV.fintype
  have hchoice (p : V) := hb p.val p.property
  choose edges b he using hchoice
  let I := V × Fin n
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let r (i : I) := nativeAbstractOutwardRow (b i.1) i.2
  let c (i : I) := nativeAbstractRowEval (r i) i.1.val
  let v (i : Fin d) := r (e i)
  let bounds (i : Fin d) := c (e i)
  have hK_eq : K = halfspacePolytope v bounds := by
    have hdescr : K = {x | ∀ i : I, nativeAbstractRowEval (r i) x ≤ c i} := by
      ext x
      constructor
      · intro hx i
        exact nativeAbstractOutwardRow_supports s i.1.val i.1.property
          (edges i.1) (b i.1) (he i.1) i.2 x hx
      · intro hx
        by_contra hxK
        have hcompact : IsCompact K := s.finite_toSet.isCompact_convexHull ℝ
        have hx0 : x ∉ halfspacePolytope v0 c0 := h0 ▸ hxK
        change ¬ ∀ i, dualProjection v0 x i ≤ c0 i at hx0
        push Not at hx0
        obtain ⟨i,hi⟩ := hx0
        let L := nativeAbstractRowEval (v0 i)
        let f := L.toContinuousLinearMap
        have ht (z : Fin n → ℝ) (hz : z ∈ K) : f z ≤ c0 i := by
          have h : z ∈ halfspacePolytope v0 c0 := h0 ▸ hz
          exact h i
        have hsK : K.Nonempty := (Finset.coe_nonempty.mpr hs).mono (subset_convexHull ℝ _)
        have hM : IsExposed ℝ K {y ∈ K | ∀ z ∈ K, f z ≤ f y} := fun _ ↦ ⟨f,rfl⟩
        obtain ⟨y,hy,hymax⟩ := hcompact.exists_isMaxOn hsK f.continuous.continuousOn
        obtain ⟨p,hp⟩ := (hM.isCompact hcompact).extremePoints_nonempty ⟨y,hy,hymax⟩
        let P : V := ⟨p,hM.isExtreme.extremePoints_subset_extremePoints hp⟩
        let B := b P
        have hcoef (j : Fin n) : 0 ≤ -f (fun k ↦ (B j k : ℝ)) := by
          apply neg_nonneg.mpr
          exact (nativeAbstractVertex_supporting_iff_edge_nonpos s p P.property
            (edges P) B (he P) f.toLinearMap).mp hp.1.2 j
        have hle : f x ≤ f p := by
          change f.toLinearMap x ≤ f.toLinearMap p
          rw [nativeAbstractOutwardRow_expansion B f.toLinearMap x,
            nativeAbstractOutwardRow_expansion B f.toLinearMap p]
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hx (P,i)) (hcoef i)
        exact (not_lt_of_ge (hle.trans (ht p hp.1.1))) hi
    rw [hdescr]
    ext x
    constructor
    · intro hx i
      exact hx (e i)
    · intro hx i
      exact e.apply_symm_apply i ▸ hx (e.symm i)
  have hfaces (i : Fin d) :
      IsFacet K {x ∈ K | dualProjection v x i = bounds i} :=
    nativeAbstractOutwardRow_isFacet s (e i).1.val (e i).1.property
      (edges (e i).1) (b (e i).1) (he (e i).1) (e i).2
  have hne (i : Fin d) : ({x ∈ K | dualProjection v x i = bounds i}).Nonempty :=
    ⟨(e i).1.val,(e i).1.property.1,rfl⟩
  have hproper (F : Set (Fin n → ℝ)) (hf : IsFacet K F) : F ≠ K := by
    intro h
    have hh := hf.2.2
    change vectorSpan ℝ K = ⊤ at hfull
    rw [h,hfull,finrank_top,Module.finrank_pi,Fintype.card_fin] at hh
    omega
  have hhrows (i : Fin d) : IsFacet (halfspacePolytope v bounds)
      {x ∈ halfspacePolytope v bounds | dualProjection v x i = bounds i} :=
    hK_eq ▸ hfaces i
  obtain ⟨k,r,heq,hinj,hrange⟩ := nativeHalfspace_dedup v bounds hhrows
    (fun i ↦ hK_eq ▸ hne i) (fun i ↦ hK_eq ▸ hproper _ (hfaces i))
  have hnew : K = halfspacePolytope (v ∘ r) (bounds ∘ r) := hK_eq.trans heq
  refine ⟨k,v ∘ r,bounds ∘ r,hnew,?_,?_,?_⟩
  · change Function.Injective (fun i : Fin k ↦ {x ∈ K | dualProjection v x (r i) = bounds (r i)})
    rw [hK_eq]
    exact hinj
  · have heq_range : range (fun i : Fin k ↦ {x ∈ K | dualProjection v x (r i) = bounds (r i)}) =
      range (fun i : Fin d ↦ {x ∈ K | dualProjection v x i = bounds i}) :=
      hK_eq.symm ▸ hrange
    intro F
    change F ∈ range (fun i : Fin k ↦ {x ∈ K | dualProjection v x (r i) = bounds (r i)}) ↔
      IsFacet K F ∧ F.Nonempty
    rw [heq_range]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨hfaces i,hne i⟩
    · rintro ⟨hF,hFne⟩
      have hF' : IsFacet (halfspacePolytope v bounds) F := hK_eq ▸ hF
      obtain ⟨i,hi⟩ := nativeHalfspace_facet_eq_row v bounds hhrows hF' hFne
        (hK_eq ▸ hproper F hF)
      exact ⟨i,(hK_eq.symm ▸ hi).symm⟩
  · intro i j hj
    exact nativeAbstractOutwardRow_primitive (b (e (r i)).1) (e (r i)).2 j hj

end CannasHarness.Delzant
