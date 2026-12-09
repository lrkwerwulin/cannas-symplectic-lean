import CannasHarness.CodexAIGCChapter23FiberChart

/-! Cannas da Silva §23.2 PDF150:b005, smooth local regular-fiber
normal form. This supplies actual smooth product charts, not a global
atlas on the level subtype. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch23MomentImage

private theorem implicit_smooth_patch {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (g : E → F) (x : E) (s : Set E) (hs : IsOpen s) (hx : x ∈ s)
    (hg : ContDiffOn ℝ ∞ g s) (hr : Function.Surjective (fderiv ℝ g x)) :
    let L := fderiv ℝ g x
    ∃ d : OpenPartialHomeomorph E (F × L.ker),
      x ∈ d.source ∧ d.source ⊆ s ∧ d x = (g x, 0) ∧
      (∀ u, (d u).1 = g u) ∧
      ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  dsimp only
  let L := fderiv ℝ g x
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have htop : L.range = ⊤ := LinearMap.range_eq_top.mpr hr
  have hstrict : HasStrictFDerivAt g L x := ((hg x hx).contDiffAt (hs.mem_nhds hx)).hasStrictFDerivAt (by simp)
  let hker : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  let P := HasStrictFDerivAt.implicitFunctionDataOfComplemented g L hstrict htop hker
  let d := hstrict.implicitToOpenPartialHomeomorphOfComplemented g L htop hker
  have he (u : E) : d u = (g u, Classical.choose hker (u - x)) :=
    hstrict.implicitToOpenPartialHomeomorphOfComplemented_apply htop hker u
  have hd : ContDiffOn ℝ ∞ d s := by
    have hsmooth : ContDiffOn ℝ ∞ (fun u : E ↦ Classical.choose hker (u - x)) s :=
      (Classical.choose hker).contDiff.comp_contDiffOn ((contDiff_id.sub contDiff_const).contDiffOn)
    exact (hg.prodMk hsmooth).congr (fun _ _ ↦ he _)
  have hDF : ContinuousOn (fderiv ℝ (d : E → F × L.ker)) s := by
    intro y hy
    exact (((hd y hy).contDiffAt (hs.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  let OK : Set (E →L[ℝ] F × L.ker) := range
    (fun A : E ≃L[ℝ] F × L.ker ↦ (A : E →L[ℝ] F × L.ker))
  have hOK : IsOpen OK := ContinuousLinearEquiv.isOpen
  have hEq : ∃ A : E ≃L[ℝ] F × L.ker, (A : E →L[ℝ] F × L.ker) = fderiv ℝ d x := by
    refine ⟨L.equivProdOfSurjectiveOfIsCompl P.rightDeriv htop P.range_rightDeriv P.isCompl_ker, ?_⟩
    exact P.hasStrictFDerivAt.hasFDerivAt.fderiv.symm
  let U := s ∩ (fderiv ℝ (d : E → F × L.ker)) ⁻¹' OK
  have hU : IsOpen U := hDF.isOpen_inter_preimage hs hOK
  have hxU : x ∈ U := ⟨hx,hEq⟩
  let e := d.restrOpen U hU
  have hxs : x ∈ e.source :=
    ⟨hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source htop hker,hxU⟩
  have hsub : e.source ⊆ s := fun _ hy ↦ hy.2.1
  refine ⟨e,hxs,hsub,hstrict.implicitToOpenPartialHomeomorphOfComplemented_self htop hker,
    fun y ↦ congrArg Prod.fst (he y), hd.mono hsub,?_⟩
  intro z hz
  have hzs := e.map_target hz
  have hzd : e.symm z ∈ s := hsub hzs
  obtain ⟨A,hA⟩ := hzs.2.2
  have hAt := (hd _ hzd).contDiffAt (hs.mem_nhds hzd)
  have hder : HasFDerivAt e (A : E →L[ℝ] F × L.ker) (e.symm z) := by
    change (A : E →L[ℝ] F × L.ker) = fderiv ℝ (d : E → F × L.ker) (e.symm z) at hA
    change HasFDerivAt (d : E → F × L.ker) (A : E →L[ℝ] F × L.ker) (e.symm z)
    rw [hA]
    exact hAt.differentiableAt (by simp) |>.hasFDerivAt
  exact (e.contDiffAt_symm hz hder hAt).contDiffWithinAt

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The regular map's actual local product chart is smooth in both
directions throughout an open source and target, not only at the center. -/
theorem regular_smooth_local_product (f : M → F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (p : M) (hr : Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) :
    let c := chartAt E p
    let K := (fderiv ℝ (f ∘ c.symm) (c p)).ker
    ∃ e : OpenPartialHomeomorph M (F × K),
      p ∈ e.source ∧ e p = (f p, 0) ∧ (∀ q ∈ e.source, (e q).1 = f q) ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × K) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,F × K) 𝓘(ℝ,E) ∞ e.symm e.target := by
  dsimp only
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let c := chartAt E p
  let x := c p
  let g := f ∘ c.symm
  have hp : p ∈ c.source := mem_chart_source E p
  have hx : x ∈ c.target := c.map_source hp
  have heq : c.symm x = p := c.left_inv hp
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source := contMDiffOn_chart
  have hcs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hg : ContDiffOn ℝ ∞ g c.target := (hf.comp_contMDiffOn hcs).contDiffOn
  let L : E →L[ℝ] F := fderiv ℝ g x
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm x
  have hcd : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  have hCB : C.comp B = ContinuousLinearMap.id ℝ E := hcd.symm_comp_deriv hp
  have hcb (v : E) : C (B v) = v := congrArg (fun T : E →L[ℝ] E ↦ T v) hCB
  have hd := mfderiv_comp x (hf.mdifferentiableAt (x := c.symm x) (by simp))
    (hcd.mdifferentiableAt_symm hx)
  rw [mfderiv_eq_fderiv, heq] at hd
  have hL (v : E) : L v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p (C v) :=
    congrArg (fun T : E →L[ℝ] F ↦ T v) hd
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨v,hv⟩ := hr y
    refine ⟨B v,?_⟩
    rw [hL,hcb,hv]
  obtain ⟨d,hdp,hds,hdx,hfst,hdf,hdi⟩ :=
    implicit_smooth_patch g x c.target c.open_target hx hg hsurj
  let e := c.trans d
  refine ⟨e,⟨hp,hdp⟩, ?_, ?_, ?_, ?_⟩
  · change d x = _
    rw [hdx]
    exact Prod.ext (congrArg f heq) rfl
  · intro q hq
    change (d (c q)).1 = f q
    exact (hfst (c q)).trans (congrArg f (c.left_inv hq.1))
  · exact hdf.contMDiffOn.comp (hc.mono (fun _ h ↦ h.1)) (fun _ h ↦ h.2)
  · exact hcs.comp (hdi.contMDiffOn.mono (fun _ h ↦ h.1)) (fun _ h ↦ h.2)

#print axioms regular_smooth_local_product
#print axioms implicit_smooth_patch
end CannasHarness.Smooth.Ch23MomentImage
