import CannasHarness.CodexAIGCChapter23OpenSlice
import CannasHarness.CodexAIGCChapter23SmoothLevelAction

/-! Cannas da Silva §23.2 PDF151:b011–013 / PDF152:b001:
the actual local action-product inverse identifies a parameter
neighborhood with its literal slice image and gives the local chart
on the product with that slice. The saturated conclusion here is
topological, not a claim of smooth inverse or quotient atlas. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice

section Transfer
variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]

/-- A parameter chart for the actual action product gives a genuine
slice image with its subspace topology, not an abstract new slice type. -/
theorem exists_embedded_slice_local_product (s : Y → X) (y₀ : Y)
    (e : OpenPartialHomeomorph (G × Y) X) (h₀ : ((1 : G),y₀) ∈ e.source)
    (he : EqOn e (fun gy : G × Y ↦ gy.1 • s gy.2) e.source) :
    ∃ (U : Set G) (V : Set Y), IsOpen U ∧ (1 : G) ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧
      let S := range (fun v : V ↦ s v.val)
      ∃ (A : V ≃ₜ S) (d : OpenPartialHomeomorph (G × S) X),
        (∀ v : V, (A v).val = s v.val) ∧
        U ×ˢ (univ : Set S) ⊆ d.source ∧
        EqOn d (fun gx : G × S ↦ gx.1 • gx.2.val) (U ×ˢ (univ : Set S)) := by
  obtain ⟨U,V,hU,h1,hV,hy,hbox⟩ := mem_nhds_prod_iff'.mp (e.open_source.mem_nhds h₀)
  let S := range (fun v : V ↦ s v.val)
  let b : V → G × Y := fun v ↦ (1,v.val)
  have hb : MapsTo b univ e.source := fun v _ ↦ hbox ⟨h1,v.property⟩
  have hbe (v : V) : e (b v) = s v.val :=
    (he (hb (mem_univ v))).trans (one_smul G _)
  have hs : Continuous (fun v : V ↦ s v.val) := by
    have hc : Continuous b := continuous_const.prodMk continuous_subtype_val
    have h := e.continuousOn.comp_continuous hc (fun v ↦ hb (mem_univ v))
    exact h.congr fun v ↦ hbe v
  have ht (q : S) : q.val ∈ e.target := by
    obtain ⟨v,hv⟩ := q.property
    change s v.val = q.val at hv
    rw [← hv,← hbe v]
    exact e.map_source (hb (mem_univ v))
  have hi (q : S) : (e.symm q.val).2 ∈ V := by
    obtain ⟨v,hv⟩ := q.property
    change s v.val = q.val at hv
    rw [← hv, ← hbe v, e.left_inv (hb (mem_univ v))]
    exact v.property
  have hir (q : S) : s (e.symm q.val).2 = q.val := by
    obtain ⟨v,hv⟩ := q.property
    change s v.val = q.val at hv
    rw [← hv, ← hbe v, e.left_inv (hb (mem_univ v))]
    exact (hbe v).symm
  let A : V ≃ₜ S :=
    { toFun := fun v ↦ ⟨s v.val,mem_range_self v⟩
      invFun := fun q ↦ ⟨(e.symm q.val).2,hi q⟩
      left_inv := by
        intro v
        apply Subtype.ext
        change (e.symm (s v.val)).2 = v.val
        rw [← hbe v,e.left_inv (hb (mem_univ v))]
      right_inv := fun q ↦ Subtype.ext (hir q)
      continuous_toFun := hs.subtype_mk _
      continuous_invFun := by
        have h := e.continuousOn_symm.comp_continuous (f := (Subtype.val : S → X))
          continuous_subtype_val ht
        exact h.snd.subtype_mk _ }
  haveI : Nonempty (G × V) := ⟨(1,⟨y₀,hy⟩)⟩
  let J : G × V → G × Y := Prod.map id Subtype.val
  have hJ : IsOpenEmbedding J :=
    (IsOpenEmbedding.id (X := G)).prodMap hV.isOpenEmbedding_subtypeVal
  let j := hJ.toOpenPartialHomeomorph J
  let B : G × S ≃ₜ G × V := (Homeomorph.refl G).prodCongr A.symm
  let d := (B.toOpenPartialHomeomorph.trans j).trans e
  refine ⟨U,V,hU,h1,hV,hy,A,d,fun _ ↦ rfl,?_,?_⟩
  · intro q hq
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
      exact mem_univ _
    · change j (B q) ∈ e.source
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
      exact hbox ⟨hq.1,(A.symm q.2).property⟩
  · intro q hq
    change e (j (B q)) = q.1 • q.2.val
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    have hmem : J (B q) ∈ U ×ˢ V := ⟨hq.1,(A.symm q.2).property⟩
    rw [he (hbox hmem)]
    have hA : s (A.symm q.2).val = q.2.val :=
      congrArg Subtype.val (A.apply_symm_apply q.2)
    change q.1 • s (A.symm q.2).val = q.1 • q.2.val
    rw [hA]

#print axioms exists_embedded_slice_local_product
end Transfer

section Level

open Ch23MomentImage
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))

/-- The regular level's native slice construction now gives a real open
saturated neighborhood. No smoothness of the global inverse is asserted. -/
theorem exists_regularZeroOpenSlice
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) (hfree : ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI : MulAction G Z := zeroLevelAction h
    ∃ (K : Submodule ℝ Q) (V : Set K), IsOpen V ∧ ∃ hv : 0 ∈ V,
      let S := range (fun v : V ↦ chartSlice p K v.val)
      ∃ (A : V ≃ₜ S) (W : Set S), IsOpen W ∧
        (∀ v : V, (A v).val = chartSlice p K v.val) ∧
        (A ⟨0,hv⟩) ∈ W ∧
        IsOpenEmbedding (sliceAction (G := G) W) := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI : MulAction G Z := zeroLevelAction h
  let a := regularZeroSmoothAction ψ η μ h hr
  haveI : ContinuousSMul G Z := ⟨a.smooth.continuous⟩
  haveI : ProperSMul G Z := compactAction_proper
  haveI : IsTopologicalGroup G := {
    continuous_mul := (contMDiff_mul 𝓘(ℝ,D) ∞).continuous
    continuous_inv := (contMDiff_inv 𝓘(ℝ,D) ∞).continuous }
  obtain ⟨K,_,e,h₀,he⟩ := exists_regularZeroSliceLocalProduct ψ η μ h hr p
  obtain ⟨U,V,hU,h1,hV,hv,A,d,hA,hd,hd'⟩ :=
    exists_embedded_slice_local_product (chartSlice p K) 0 e h₀ he
  let p' := A ⟨0,hv⟩
  have hp' : p'.val = p := (hA _).trans (chartSlice_zero p K)
  have hp'free : ∀ g : G, g • p'.val = p'.val → g = 1 := by
    intro g hg
    rw [hp'] at hg
    exact hfree g (congrArg Subtype.val hg)
  obtain ⟨W,hW,hw,_,hemb⟩ := exists_openEmbedding_sliceAction p' hp'free hU h1
    isOpen_univ (mem_univ p') d hd hd'
  exact ⟨K,V,hV,hv,A,W,hW,hA,hw,hemb⟩

#print axioms exists_regularZeroOpenSlice
end Level

end CannasHarness.Smooth.Ch23ProperSlice
