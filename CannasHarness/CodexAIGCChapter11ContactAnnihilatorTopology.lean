import CannasHarness.CodexAIGCChapter11ContactAnnihilator
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Topology of the punctured contact annihilator -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped ContDiff Manifold
open Bundle Set Filter Topology

namespace CannasHarness.Smooth.Ch11ContactAnnihilator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Cotangent coefficients in the actual Hom-bundle trivialization. -/
def coordinateCovector (a : M) (z : CotangentBundle E M) : E →L[ℝ] ℝ :=
  ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ,E)) ℝ (Bundle.Trivial M ℝ)
    a z.proj a z.proj z.snd

private abbrev fromAlt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm

theorem coordinateCovector_section (α : Form E M 1) (a x : M)
    (hx : x ∈ (chartAt E a).source) :
    coordinateCovector a (cotangentSection α x) =
      fromAlt (Form.inChart α a (chartAt E a x)) := by
  have hd : (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ x =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E a).symm (chartAt E a x) := by
    simpa only [extChartAt_coe_symm, extChartAt_coe, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, mfderivWithin_univ, Function.comp_id, Function.id_comp] using
      (TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ,E)) hx)
  change (ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ,E)) ℝ
    (Bundle.Trivial M ℝ) a x a x (covector α x)) = _
  rw [ContinuousLinearMap.inCoordinates, hd]
  have hc : (chartAt E a).symm (chartAt E a x) = x := (chartAt E a).left_inv hx
  ext u
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ x
    (covector α x (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E a).symm (chartAt E a x) u)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  change α x (fun _ ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E a).symm (chartAt E a x) u) = _
  change α x (fun _ ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E a).symm (chartAt E a x) u) =
    α ((chartAt E a).symm (chartAt E a x))
      (fun _ ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E a).symm (chartAt E a x) u)
  rw [hc]

/-- The chart smoothness predicate on the project's genuine one-forms implies
smoothness of the same field as a section of the actual cotangent bundle. -/
theorem cotangentSection_contMDiff (α : Form E M 1) (hα : Form.IsSmooth α) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,CotangentModel E) ∞ (cotangentSection α) := by
  intro p
  rw [modelWithCornersSelf_prod]
  refine (contMDiffAt_hom_bundle (IB := 𝓘(ℝ,E)) (IM := 𝓘(ℝ,E))
    (n := ∞) (cotangentSection α) (x₀ := p)).mpr ⟨contMDiffAt_id, ?_⟩
  change ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E →L[ℝ] ℝ) ∞
    (fun q ↦ coordinateCovector p (cotangentSection α q)) p
  have hcp : p ∈ (chartAt E p).source := mem_chart_source E p
  have hct : (chartAt E p) p ∈ (chartAt E p).target := (chartAt E p).map_source hcp
  have h1 : ContDiffAt ℝ ∞ (Form.inChart α p) (chartAt E p p) :=
    (hα p _ hct).contDiffAt ((chartAt E p).open_target.mem_nhds hct)
  have h2 : ContDiff ℝ ∞ (fromAlt (E := E)) := fromAlt.toContinuousLinearEquiv.contDiff
  have hchart := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p) hcp
  have hh := ((h2.contDiffAt.comp _ h1).contMDiffAt).comp p hchart
  apply hh.congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds hcp] with q hq
  exact coordinateCovector_section α p q hq

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem section_smooth_of_global (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) : Form.IsSmooth α := by
  intro p
  simpa using hα.1 p

/-- Scalar multiplication commutes with the chosen native trivialization. -/
theorem coordinateCovector_smul (a p : M) (t : ℝ) (η : CotangentFiber E M p) :
    coordinateCovector a (⟨p, t • η⟩ : CotangentBundle E M) =
      t • coordinateCovector a (⟨p, η⟩ : CotangentBundle E M) := by
  ext u
  simp [coordinateCovector, ContinuousLinearMap.inCoordinates]

/-- The trivialized fiber coordinate near any point over the chart center. -/
theorem coordinateCovector_continuousAt (z : CotangentBundle E M) :
    ContinuousAt (coordinateCovector z.proj) z := by
  have hh := (continuousAt_hom_bundle (RingHom.id ℝ) (fun w : CotangentBundle E M ↦ w) (x₀ := z)).mp
    continuousAt_id
  exact hh.2

private theorem coordinateCovector_section_ne_zero (α : Form E M 1) (p : M)
    (ha : α p ≠ 0) : coordinateCovector p (cotangentSection α p) ≠ 0 := by
  have hs := mem_chart_source E p
  have ht : p ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hs
  have htr : p ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := mem_baseSet_trivializationAt _ _ _
  intro h
  have ⟨u, hu⟩ : ∃ u : TangentSpace 𝓘(ℝ,E) p, covector α p u ≠ 0 := by
    by_contra! hn
    exact covector_ne_zero α p ha (ContinuousLinearMap.ext hn)
  have hh : ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ,E)) ℝ
      (Bundle.Trivial M ℝ) p p p p (covector α p) = 0 := h
  rw [ContinuousLinearMap.inCoordinates_eq ht htr] at hh
  let e := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearEquivAt ℝ p ht
  let e' := (trivializationAt ℝ (Bundle.Trivial M ℝ) p).continuousLinearEquivAt ℝ p htr
  have he := DFunLike.congr_fun hh (e u)
  change e' (covector α p (e.symm (e u))) = 0 at he
  rw [e.symm_apply_apply, ← e'.map_zero] at he
  exact hu (e'.injective he)

abbrev NonzeroReal := {t : ℝ // t ≠ 0}

/-- The scalar ray construction in the ambient cotangent bundle. -/
def rayPoint (α : Form E M 1) (p : M) (t : ℝ) : CotangentBundle E M :=
  ⟨p, t • covector α p⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem rayPoint_mem (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) (p : M) (t : ℝ) (ht : t ≠ 0) :
    rayPoint α p t ∈ puncturedSet H := by
  change ∀ v, v ∈ H.hyperplanes p ↔ t * covector α p v = 0
  intro v
  rw [(hα.2 p (mem_univ _)).2 v, ← covector_apply]
  simp [ht]

private def rayTo (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) (x : M × NonzeroReal) : Punctured H :=
  ⟨rayPoint α x.1 x.2.val, rayPoint_mem H α hα x.1 x.2.val x.2.property⟩

private def rayScale (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) (z : Punctured H) : NonzeroReal :=
  ⟨Classical.choose (existsUnique_nonzeroScale H z α hα),
    (Classical.choose_spec (existsUnique_nonzeroScale H z α hα)).1.1⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem rayScale_spec (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) (z : Punctured H) :
    z.val.snd = (rayScale H α hα z).val • covector α z.val.proj :=
  (Classical.choose_spec (existsUnique_nonzeroScale H z α hα)).1.2

/-- The actual dilation map into T*M is continuous. -/
theorem continuous_rayPoint (α : Form E M 1) (hα : Form.IsSmooth α) :
    Continuous (fun x : M × ℝ ↦ rayPoint α x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine (continuousAt_hom_bundle (RingHom.id ℝ) (fun y : M × ℝ ↦ rayPoint α y.1 y.2)
    (x₀ := x)).mpr ⟨continuous_fst.continuousAt, ?_⟩
  change ContinuousAt (fun y : M × ℝ ↦ coordinateCovector x.1 (rayPoint α y.1 y.2)) x
  have hs : ContinuousAt (fun p : M ↦ coordinateCovector x.1 (cotangentSection α p)) x.1 :=
    (coordinateCovector_continuousAt (cotangentSection α x.1)).comp
      (cotangentSection_contMDiff α hα).continuous.continuousAt
  have hsc := continuous_snd.continuousAt.smul (hs.comp (continuous_fst.continuousAt (x := x)))
  apply hsc.congr
  exact Filter.Eventually.of_forall fun y ↦ (coordinateCovector_smul x.1 y.1 y.2 (covector α y.1)).symm

private theorem continuous_rayScale (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) :
    Continuous (fun z : Punctured H ↦ (rayScale H α hα z).val) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := z.val.proj
  have hp : Continuous (fun w : Punctured H ↦ w.val.proj) :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).comp continuous_subtype_val
  have hn := coordinateCovector_section_ne_zero α a ((hα.2 a (mem_univ _)).1)
  obtain ⟨u, hu⟩ : ∃ u : E, coordinateCovector a (cotangentSection α a) u ≠ 0 := by
    by_contra! hn'
    exact hn (ContinuousLinearMap.ext hn')
  let den (w : Punctured H) := coordinateCovector a (cotangentSection α w.val.proj) u
  let num (w : Punctured H) := coordinateCovector a w.val u
  have hden : ContinuousAt den z := by
    have hc : ContinuousAt (fun w : Punctured H ↦ cotangentSection α w.val.proj) z :=
      ((cotangentSection_contMDiff α (section_smooth_of_global H α hα)).continuous.comp hp).continuousAt
    have hc' : ContinuousAt (coordinateCovector a) (cotangentSection α z.val.proj) :=
      coordinateCovector_continuousAt (cotangentSection α a)
    have hh : ContinuousAt (fun w : Punctured H ↦ coordinateCovector a (cotangentSection α w.val.proj)) z :=
      ContinuousAt.comp (f := fun w : Punctured H ↦ cotangentSection α w.val.proj)
        (g := coordinateCovector a) (x := z) hc' hc
    exact hh.clm_apply (continuousAt_const (y := u))
  have hnum : ContinuousAt num z :=
    ((coordinateCovector_continuousAt z.val).comp continuous_subtype_val.continuousAt).clm_apply
      (continuousAt_const (y := u))
  have hnear : ∀ᶠ w in 𝓝 z, den w ≠ 0 :=
    hden.eventually_ne hu
  apply (hnum.div hden hu).congr
  filter_upwards [hnear] with w hw
  have hnum' : num w = (rayScale H α hα w).val * den w := by
    have hξ := rayScale_spec H α hα w
    obtain ⟨⟨q, ξ⟩, hq⟩ := w
    change ξ = _ at hξ
    change coordinateCovector a (⟨q, ξ⟩ : CotangentBundle E M) u = _
    let t := (rayScale H α hα ⟨⟨q, ξ⟩, hq⟩).val
    change coordinateCovector a (⟨q, ξ⟩ : CotangentBundle E M) u =
      t * coordinateCovector a (cotangentSection α q) u
    calc
      _ = coordinateCovector a (⟨q, t • covector α q⟩ : CotangentBundle E M) u :=
        congrArg (fun η : CotangentFiber E M q ↦ coordinateCovector a
          (⟨q, η⟩ : CotangentBundle E M) u) hξ
      _ = _ := by rw [coordinateCovector_smul]; rfl
  change num w / den w = (rayScale H α hα w).val
  rw [hnum', mul_div_cancel_right₀ _ hw]

/-- For a global defining form, the product with the nonzero real scalars
is homeomorphic to the full punctured annihilator in the actual subspace
topology from the cotangent bundle. -/
def puncturedHomeomorph (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) : M × NonzeroReal ≃ₜ Punctured H where
  toFun := rayTo H α hα
  invFun z := ⟨z.val.proj, rayScale H α hα z⟩
  left_inv x := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      exact (existsUnique_nonzeroScale H (rayTo H α hα x) α hα).unique
        ⟨(rayScale H α hα _).property, rayScale_spec H α hα _⟩ ⟨x.2.property, rfl⟩
  right_inv z := by
    obtain ⟨⟨p, ξ⟩, hz⟩ := z
    apply Subtype.ext
    exact congrArg (fun η : CotangentFiber E M p ↦
      (⟨p, η⟩ : CotangentBundle E M)) (rayScale_spec H α hα ⟨⟨p, ξ⟩, hz⟩).symm
  continuous_toFun := by
    have hc := (continuous_rayPoint α (section_smooth_of_global H α hα)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
        Continuous (fun x : M × NonzeroReal ↦ (x.1, x.2.val)))
    exact hc.subtype_mk _
  continuous_invFun :=
    ((FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).comp
      continuous_subtype_val).prodMk ((continuous_rayScale H α hα).subtype_mk _)

/-- The positive half is homeomorphic to the base times the strictly positive
scalings, with the topology induced from the actual cotangent bundle. -/
def positiveRayHomeomorph (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) :
    M × {t : ℝ // 0 < t} ≃ₜ {z : Punctured H // positiveRay α z.val} where
  toEquiv := positiveRayEquiv H α hα
  continuous_toFun := by
    have hf : Continuous (fun x : M × {t : ℝ // 0 < t} ↦
        (x.1, (⟨x.2.val, ne_of_gt x.2.property⟩ : NonzeroReal))) :=
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    exact ((puncturedHomeomorph H α hα).continuous.comp hf).subtype_mk _
  continuous_invFun := by
    let h := puncturedHomeomorph H α hα
    have hbase : Continuous (fun z : {z : Punctured H // positiveRay α z.val} ↦ z.val.val.proj) :=
      continuous_fst.comp (h.symm.continuous.comp continuous_subtype_val)
    have ht : Continuous (fun z : {z : Punctured H // positiveRay α z.val} ↦
      (rayScale H α hα z.val).val) := (continuous_rayScale H α hα).comp continuous_subtype_val
    have hte : (fun z : {z : Punctured H // positiveRay α z.val} ↦
        Classical.choose z.property) = (fun z ↦ (rayScale H α hα z.val).val) := by
      funext z
      exact (existsUnique_nonzeroScale H z.val α hα).unique
        ⟨ne_of_gt (Classical.choose_spec z.property).1, (Classical.choose_spec z.property).2⟩
        ⟨(rayScale H α hα z.val).property, rayScale_spec H α hα z.val⟩
    change Continuous (fun z : {z : Punctured H // positiveRay α z.val} ↦
      (z.val.val.proj, (⟨Classical.choose z.property, (Classical.choose_spec z.property).1⟩ : {t : ℝ // 0 < t})))
    exact hbase.prodMk ((hte.symm ▸ ht).subtype_mk _)

/-- The genuine orbit quotient with its quotient topology over a cooriented
contact manifold. The proof uses a continuous section from the defining form. -/
def orbitQuotientHomeomorph (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) :
    MulAction.orbitRel.Quotient ℝˣ (Punctured H) ≃ₜ M where
  toEquiv := orbitQuotientEquiv H
  continuous_toFun :=
    ((FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).comp
      continuous_subtype_val).quotient_lift _
  continuous_invFun := by
    let sectionMap (p : M) := rayTo H α hα (p, ⟨1, one_ne_zero⟩)
    have hs : Continuous sectionMap :=
      (puncturedHomeomorph H α hα).continuous.comp (continuous_id.prodMk continuous_const)
    have he : ((orbitQuotientEquiv H).symm : M → MulAction.orbitRel.Quotient ℝˣ (Punctured H)) =
        (fun p ↦ Quotient.mk _ (sectionMap p)) := by
      funext p
      apply (orbitQuotientEquiv H).injective
      exact (orbitQuotientEquiv H).apply_symm_apply p
    change Continuous ((orbitQuotientEquiv H).symm : M → MulAction.orbitRel.Quotient ℝˣ (Punctured H))
    rw [he]
    exact continuous_quotient_mk'.comp hs

end CannasHarness.Smooth.Ch11ContactAnnihilator
