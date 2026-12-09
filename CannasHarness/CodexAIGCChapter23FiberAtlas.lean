import CannasHarness.CodexAIGCChapter23FiberTransitions

/-! Cannas da Silva §23.2 PDF150:b005: a genuine compatible smooth
atlas on the literal regular fiber, with its inherited topology. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set ChartedSpace
attribute [local instance] Classical.propDecidable

namespace CannasHarness.Smooth.Ch23MomentImage

section Slice
variable {F K Q M : Type*} [TopologicalSpace M] [TopologicalSpace F] [TopologicalSpace K]
  [TopologicalSpace Q]
variable (f : M → F) (y : F)
local notation "Z" => {x : M // f x = y}

private def patch (e : OpenPartialHomeomorph M (F × K)) (A : Q ≃ₜ K)
    (h : ∀ q ∈ e.source, (e q).1 = f q) (p : Z) :
    OpenPartialHomeomorph Z Q where
  toFun z := A.symm (e z.val).2
  invFun k := if hk : (y,A k) ∈ e.target then
    ⟨e.symm (y,A k), (h _ (e.map_target hk)).symm.trans (congrArg Prod.fst (e.right_inv hk))⟩
    else p
  source := Subtype.val ⁻¹' e.source
  target := (fun k ↦ (y,A k)) ⁻¹' e.target
  map_source' z hz := by
    have he : e z.val = (y,(e z.val).2) := Prod.ext ((h z.val hz).trans z.property) rfl
    change (y,A (A.symm (e z.val).2)) ∈ e.target
    rw [A.apply_symm_apply, ← he]
    exact e.map_source hz
  map_target' k hk := by
    change (y,A k) ∈ e.target at hk
    change (if ht : (y,A k) ∈ e.target then _ else p).val ∈ e.source
    rw [dif_pos hk]
    exact e.map_target hk
  left_inv' z hz := by
    have he : e z.val = (y,(e z.val).2) := Prod.ext ((h z.val hz).trans z.property) rfl
    apply Subtype.ext
    change (if ht : (y,A (A.symm (e z.val).2)) ∈ e.target then _ else p).val = z.val
    have ht : (y,A (A.symm (e z.val).2)) ∈ e.target := by
      rw [A.apply_symm_apply, ← he]
      exact e.map_source hz
    rw [dif_pos ht]
    change e.symm (y,A (A.symm (e z.val).2)) = z.val
    rw [A.apply_symm_apply, ← he]
    exact e.left_inv hz
  right_inv' k hk := by
    change (y,A k) ∈ e.target at hk
    change A.symm (e (if ht : (y,A k) ∈ e.target then _ else p).val).2 = k
    rw [dif_pos hk]
    change A.symm (e (e.symm (y,A k))).2 = k
    rw [e.right_inv hk]
    exact A.symm_apply_apply k
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_const.prodMk A.continuous)
  continuousOn_toFun :=
    A.symm.continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn
        (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz ↦ hz)))
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply continuous_induced_rng.mpr
    have hc : Continuous (fun k : ((fun k : Q ↦ (y,A k)) ⁻¹' e.target) ↦
        (⟨(y,A k.val),k.property⟩ : e.target)) :=
      ((continuous_const.prodMk A.continuous).comp continuous_subtype_val).subtype_mk _
    have hs := e.continuousOn_symm.restrict.comp hc
    convert hs using 1
    funext k
    change (if ht : (y,A k.val) ∈ e.target then _ else p).val = e.symm (y,A k.val)
    have hk : (y,A k.val) ∈ e.target := k.property
    rw [dif_pos hk]

end Slice

section Atlas
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (f : M → F) (y : F)
local notation "Z" => {x : M // f x = y}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ F))


private abbrev K (p : Z) :=
  (fderiv ℝ (f ∘ (chartAt E p.val).symm) (chartAt E p.val p.val)).ker

private def prodChart
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val))
    (p : Z) : OpenPartialHomeomorph M (F × K (E := E) f y p) :=
  (regular_smooth_local_product (E := E) f hf p.val (hr p)).choose

private theorem prodChart_props (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val))
    (p : Z) :
    p.val ∈ (prodChart (E := E) f y hf hr p).source ∧
    prodChart (E := E) f y hf hr p p.val = (f p.val,0) ∧
    (∀ q ∈ (prodChart (E := E) f y hf hr p).source, (prodChart (E := E) f y hf hr p q).1 = f q) ∧
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × K (E := E) f y p) ∞ (prodChart (E := E) f y hf hr p)
      (prodChart (E := E) f y hf hr p).source ∧
    ContMDiffOn 𝓘(ℝ,F × K (E := E) f y p) 𝓘(ℝ,E) ∞ (prodChart (E := E) f y hf hr p).symm
      (prodChart (E := E) f y hf hr p).target :=
  (regular_smooth_local_product (E := E) f hf p.val (hr p)).choose_spec

private def kernelModel
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val))
    (p : Z) : Q ≃L[ℝ] K (E := E) f y p :=
  regularChartKernelModel (E := E) f hf p.val (hr p)

private def levelChart (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val))
    (p : Z) : OpenPartialHomeomorph Z Q :=
  patch f y (prodChart (E := E) f y hf hr p) (kernelModel (E := E) f y hf hr p).toHomeomorph
    (prodChart_props (E := E) f y hf hr p).2.2.1 p

/-- Charted space on the literal regular fiber with inherited topology. -/
@[implicit_reducible] def regularFiberChartedSpace (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val)) : ChartedSpace Q Z where
  atlas := range (levelChart (E := E) f y hf hr)
  chartAt := levelChart (E := E) f y hf hr
  mem_chart_source p := (prodChart_props (E := E) f y hf hr p).1
  chart_mem_atlas p := mem_range_self p

theorem regularFiberIsManifold (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val)) :
    letI := regularFiberChartedSpace (E := E) f y hf hr
    IsManifold 𝓘(ℝ,Q) ∞ Z := by
  letI := regularFiberChartedSpace (E := E) f y hf hr
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  let e := prodChart (E := E) f y hf hr p
  let d := prodChart (E := E) f y hf hr q
  let A := kernelModel (E := E) f y hf hr p
  let B := kernelModel (E := E) f y hf hr q
  let P := levelChart (E := E) f y hf hr p
  let S := levelChart (E := E) f y hf hr q
  suffices hs : ContDiffOn ℝ ∞ (P.symm.trans S : Q → Q) (P.symm.trans S).source by
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
      Function.comp_id, Function.id_comp, preimage_id, inter_univ] using hs
  have hs := fiberTransition_fixed_model y e d A B
    (prodChart_props (E := E) f y hf hr p).2.2.2.2 (prodChart_props (E := E) f y hf hr q).2.2.2.1
  have hval {k : Q} (hk : k ∈ (P.symm.trans S).source) :
      (P.symm k).val = e.symm (y,A k) := by
    have ht : (y,A k) ∈ e.target := hk.1
    change (if h₁ : (y,A k) ∈ e.target then _ else p).val = _
    rw [dif_pos ht]
    rfl
  have hsub : (P.symm.trans S).source ⊆ A ⁻¹' fiberOverlap y e d := by
    intro k hk
    have ht : (y,A k) ∈ e.target := hk.1
    have hs : (P.symm k).val ∈ d.source := hk.2
    rw [hval hk] at hs
    exact ⟨ht,hs⟩
  apply (hs.mono hsub).congr
  intro k hk
  change B.symm (d (P.symm k).val).2 = B.symm (d (e.symm (y,A k))).2
  rw [hval hk]

/-- The literal fiber inclusion is smooth in the same installed atlas. -/
theorem regularFiberInclusion_contMDiff
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val)) :
    letI := regularFiberChartedSpace (E := E) f y hf hr
    ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,E) ∞ (Subtype.val : Z → M) := by
  letI := regularFiberChartedSpace (E := E) f y hf hr
  letI := regularFiberIsManifold (E := E) f y hf hr
  intro p
  let e := prodChart (E := E) f y hf hr p
  let A := kernelModel (E := E) f y hf hr p
  let P := levelChart (E := E) f y hf hr p
  have hp : p ∈ P.source := (prodChart_props (E := E) f y hf hr p).1
  have hm : P ∈ IsManifold.maximalAtlas 𝓘(ℝ,Q) ∞ Z :=
    IsManifold.subset_maximalAtlas (show P ∈ atlas Q Z from mem_range_self p)
  have hrp : ContMDiffAt 𝓘(ℝ,Q) 𝓘(ℝ,Q) ∞ P p :=
    contMDiffAt_of_mem_maximalAtlas hm hp
  have hin : ContDiff ℝ ∞ (fun k : Q ↦ (y,A k)) :=
    contDiff_const.prodMk A.contDiff
  have hwrite : ContMDiffOn 𝓘(ℝ,Q) 𝓘(ℝ,E) ∞ (fun k : Q ↦ e.symm (y,A k)) P.target :=
    (prodChart_props (E := E) f y hf hr p).2.2.2.2.comp
      hin.contMDiff.contMDiffOn (fun _ hk ↦ hk)
  have ht := P.map_source hp
  have hw := (hwrite (P p) ht).contMDiffAt (P.open_target.mem_nhds ht)
  apply (hw.comp p hrp).congr_of_eventuallyEq
  filter_upwards [P.open_source.mem_nhds hp] with z hz
  have hval {k : Q} (hk : k ∈ P.target) : (P.symm k).val = e.symm (y,A k) := by
    have ht : (y,A k) ∈ e.target := hk
    change (if h₁ : (y,A k) ∈ e.target then _ else p).val = _
    rw [dif_pos ht]
    rfl
  change z.val = e.symm (y,A (P z))
  rw [← hval (P.map_source hz), P.left_inv hz]

#print axioms regularFiberInclusion_contMDiff
end Atlas

#print axioms regularFiberChartedSpace
#print axioms regularFiberIsManifold
end CannasHarness.Smooth.Ch23MomentImage
