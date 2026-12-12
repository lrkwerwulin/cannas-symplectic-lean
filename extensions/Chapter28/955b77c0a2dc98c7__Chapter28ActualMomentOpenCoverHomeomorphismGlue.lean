import CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
namespace CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
variable {M N E I : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- Local comparisons between the actual open preimages of the same
marked moment patches. No other topology or local coordinates are
substituted for their original subtype topologies. -/
structure ActualMomentOpenComparisons (μ : M→E) (ν : N→E) (U : I→Set E) where
  patch : ∀ i, (μ ⁻¹' U i)≃ₜ(ν ⁻¹' U i)
  moment : ∀ i (x : μ ⁻¹' U i),ν (patch i x : N)=μ x

theorem ActualMomentOpenComparisons.symm_moment
    {μ : M→E} {ν : N→E} {U : I→Set E} (D : ActualMomentOpenComparisons μ ν U)
    (i : I) (y : ν ⁻¹' U i) :
    μ ((D.patch i).symm y:M)=ν y := by
  have h := (D.moment i ((D.patch i).symm y)).symm
  rw [(D.patch i).apply_symm_apply] at h
  exact h

variable [TopologicalSpace E]

/-- Compatible actual moment-preserving local homeomorphisms glue to
a true global moment-preserving homeomorphism, with precise equality on
each original patch in BOTH directions established in the proof. -/
theorem actualMomentOpenComparisons_glue
    (μ : M→E) (ν : N→E) (hμ : Continuous μ) (hν : Continuous ν)
    (U : I→Set E) (hU : ∀i,IsOpen (U i))
    (hM : ∀ x,∃ i,μ x∈U i) (hN : ∀ y,∃ i,ν y∈U i)
    (D : ActualMomentOpenComparisons μ ν U)
    (hO : ∀ i j (x : M) (hi : μ x∈U i) (hj : μ x∈U j),
      (D.patch i ⟨x,hi⟩ : N)=D.patch j ⟨x,hj⟩) :
    ∃ e : M≃ₜN, (∀ x,ν (e x)=μ x) ∧
      ∀ i (x : M) (hx : μ x∈U i),e x=(D.patch i ⟨x,hx⟩ : N) := by
  let f (x:M) : N := (D.patch (Classical.choose (hM x)) ⟨x,Classical.choose_spec (hM x)⟩).val
  let g (y:N) : M := ((D.patch (Classical.choose (hN y))).symm ⟨y,Classical.choose_spec (hN y)⟩).val
  have hfLoc (i:I) (x:M) (hx:μ x∈U i) : f x=(D.patch i ⟨x,hx⟩:N) :=
    hO (Classical.choose (hM x)) i x (Classical.choose_spec (hM x)) hx
  have hf (x:M) : ν (f x)=μ x := D.moment (Classical.choose (hM x)) _
  have hg (y:N) : μ (g y)=ν y := D.symm_moment (Classical.choose (hN y)) _
  have hInj : Injective f := by
    intro x y hy
    obtain ⟨i,hi⟩ := hM x
    have hμeq : μ x=μ y := (hf x).symm.trans (congrArg ν hy |>.trans (hf y))
    have hiy : μ y∈U i := hμeq ▸ hi
    have he : D.patch i ⟨x,hi⟩=D.patch i ⟨y,hiy⟩ :=
      Subtype.ext ((hfLoc i x hi).symm.trans (hy.trans (hfLoc i y hiy)))
    exact congrArg Subtype.val ((D.patch i).injective he)
  have hRight : RightInverse g f := by
    intro y
    let i := Classical.choose (hN y)
    have hi : ν y∈U i := Classical.choose_spec (hN y)
    have hgi : μ (g y)∈U i := (hg y).symm ▸ hi
    have hfg := hfLoc i (g y) hgi
    change f (g y)=(D.patch i ((D.patch i).symm ⟨y,hi⟩)).val at hfg
    exact hfg.trans (congrArg Subtype.val ((D.patch i).apply_symm_apply ⟨y,hi⟩))
  have hgLoc (i:I) (y:N) (hy:ν y∈U i) : g y=((D.patch i).symm ⟨y,hy⟩:M) := by
    apply hInj
    rw [hRight]
    have hg' := D.symm_moment i ⟨y,hy⟩
    have hfg := hfLoc i ((D.patch i).symm ⟨y,hy⟩).val (hg'.symm ▸ hy)
    change f ((D.patch i).symm ⟨y,hy⟩).val=(D.patch i ((D.patch i).symm ⟨y,hy⟩)).val at hfg
    exact (hfg.trans (congrArg Subtype.val ((D.patch i).apply_symm_apply ⟨y,hy⟩))).symm
  have hF : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨i,hi⟩ := hM x
    apply ContinuousOn.continuousAt (s:=μ ⁻¹' U i) _ (((hU i).preimage hμ).mem_nhds hi)
    rw [continuousOn_iff_continuous_restrict]
    have hEq : (μ ⁻¹' U i).restrict f=(fun z : μ ⁻¹' U i => (D.patch i z:N)) :=
      funext (fun z=>hfLoc i z.val z.property)
    rw [hEq]
    exact continuous_subtype_val.comp (D.patch i).continuous
  have hG : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨i,hi⟩ := hN y
    apply ContinuousOn.continuousAt (s:=ν ⁻¹' U i) _ (((hU i).preimage hν).mem_nhds hi)
    rw [continuousOn_iff_continuous_restrict]
    have hEq : (ν ⁻¹' U i).restrict g=(fun z : ν ⁻¹' U i => ((D.patch i).symm z:M)) :=
      funext (fun z=>hgLoc i z.val z.property)
    rw [hEq]
    exact continuous_subtype_val.comp (D.patch i).symm.continuous
  let e : M≃ₜN := ⟨⟨f,g,fun x=>hInj (hRight (f x)),hRight⟩,hF,hG⟩
  exact ⟨e,hf,hfLoc⟩

end CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
