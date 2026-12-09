import CannasHarness.CodexAIGCChapter11ContactAnnihilatorSignedRays

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open scoped ContDiff Manifold Topology
open Bundle Set Filter
namespace CannasHarness.Smooth.Ch11ContactAnnihilator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local instance signedHomeoProductCharts : ChartedSpace (E × ℝ) (M × ℝ) := by
  change ChartedSpace (ModelProd E ℝ) (M × ℝ)
  infer_instance

abbrev PuncturedOver (H : ContactStructure E M) (U : Set M) :=
  {z : Punctured H // z.val.proj ∈ U}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem signedRay_mem (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U)
    (p : U) (t : NonzeroReal) : rayPoint α p t ∈ puncturedSet H := by
  change ∀ v, v ∈ H.hyperplanes ↑p ↔ (t.val * covector α p v = 0)
  intro v
  rw [(hα.2 p p.property).2 v,← covector_apply]
  simp [t.property]

def localSignedRay (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U)
    (x : U × NonzeroReal) : PuncturedOver H U :=
  ⟨⟨rayPoint α x.1 x.2,signedRay_mem H α hα x.1 x.2⟩,x.1.property⟩

private theorem localSignedScaleExists (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z : PuncturedOver H U) : ∃ t : ℝ, t ≠ 0 ∧ rayPoint α z.val.val.proj t = z.val.val := by
  obtain ⟨v,_,_,hz⟩ := signedRayRatio_exists_at_punctured H α hα hU z.val z.property
  exact ⟨signedRayRatio α z.val.val.proj v z.val.val,hz⟩

def localSignedScale (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z : PuncturedOver H U) : NonzeroReal :=
  ⟨(localSignedScaleExists H α hα hU z).choose,
    (localSignedScaleExists H α hα hU z).choose_spec.1⟩

theorem localSignedScale_realizes (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z : PuncturedOver H U) :
    rayPoint α z.val.val.proj (localSignedScale H α hα hU z) = z.val.val :=
  (localSignedScaleExists H α hα hU z).choose_spec.2

/-- The inverse scalar is the actual one-coordinate ratio wherever the
chosen denominator is nonzero; no orientation sign restriction. -/
theorem localSignedScale_eq_ratio (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z : PuncturedOver H U) (a : M) (v : E)
    (hv : coordinateCovector a (cotangentSection α z.val.val.proj) v ≠ 0) :
    (localSignedScale H α hα hU z : ℝ) = signedRayRatio α a v z.val.val := by
  have he := signedRayRatio_rayPoint α a z.val.val.proj v (localSignedScale H α hα hU z) hv
  rw [localSignedScale_realizes H α hα hU z] at he
  exact he.symm

private theorem localSignedScale_continuous (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U) :
    Continuous (localSignedScale H α hα hU) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := z.val.val.proj
  let j : PuncturedOver H U → CotangentBundle E M := fun w => w.val.val
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  have hp : Continuous (fun w : PuncturedOver H U => w.val.val.proj) :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).comp hj
  obtain ⟨v,hv,hs,_,_⟩ := signedRayRatio_exists_at_punctured H α hα hU z.val z.property
  have hd := definingForm_coordinateEvaluation_smoothAt α hα.1 hU z.property v
  have hnear := hp.continuousAt.eventually (hd.continuousAt.eventually_ne hv)
  have hsj : ContinuousAt (signedRayRatio α a v) (j z) := hs.continuousAt
  have hh : ContinuousAt (signedRayRatio α a v ∘ j) z := hsj.comp (hj.continuousAt (x := z))
  refine hh.congr ?_
  filter_upwards [hnear] with w hw
  exact (localSignedScale_eq_ratio H α hα hU w a v hw).symm

/-- Signed local product on the genuine punctured cotangent subtype over U,
with the topologies inherited from the ambient cotangent and real line. -/
def localSignedRayHomeomorph (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U) :
    U × NonzeroReal ≃ₜ PuncturedOver H U where
  toFun := localSignedRay H α hα
  invFun z := ⟨⟨z.val.val.proj,z.property⟩,localSignedScale H α hα hU z⟩
  left_inv x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      have hz := signedRayRatio_exists_at_punctured H α hα hU
        (localSignedRay H α hα x).val (localSignedRay H α hα x).property
      obtain ⟨v,hv,_,_,_⟩ := hz
      exact (localSignedScale_eq_ratio H α hα hU _ _ v hv).trans
        (signedRayRatio_rayPoint α x.1 x.1 v x.2 hv)
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact localSignedScale_realizes H α hα hU z
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    let f : U × NonzeroReal → M × ℝ := fun x => (x.1.val,x.2.val)
    have hf : Continuous f :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (signedRayParam_contMDiffAt α hα.1 hU (f x) x.1.property).continuousAt.comp hf.continuousAt
  continuous_invFun := by
    have hq : Continuous (fun z : PuncturedOver H U => z.val.val.proj) :=
      (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (hq.subtype_mk _).prodMk (localSignedScale_continuous H α hα hU)

#print axioms localSignedScale_eq_ratio
#print axioms localSignedRayHomeomorph

/-- Actual open patch of the punctured cotangent subtype above a base open. -/
def puncturedOpenOver (H : ContactStructure E M) {U : Set M} (hU : IsOpen U) :
    TopologicalSpace.Opens (Punctured H) :=
  ⟨{z | z.val.proj ∈ U}, (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).comp
    continuous_subtype_val |>.isOpen_preimage U hU⟩

/-- An honest local product chart with open source and target, on the actual
subspace rather than on an abstractly transported punctured carrier. -/
def signedRayOpenProduct (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) : OpenPartialHomeomorph (Punctured H) (M × ℝ) := by
  let S := puncturedOpenOver H hU
  let Uo : TopologicalSpace.Opens M := ⟨U,hU⟩
  let Lo : TopologicalSpace.Opens ℝ := ⟨{t | t ≠ 0},isOpen_ne⟩
  let eS := S.openPartialHomeomorphSubtypeCoe ⟨z₀⟩
  let eU := Uo.openPartialHomeomorphSubtypeCoe ⟨⟨z₀.val.val.proj,z₀.property⟩⟩
  let eL := Lo.openPartialHomeomorphSubtypeCoe ⟨⟨1,one_ne_zero⟩⟩
  exact (eS.symm.transHomeomorph (localSignedRayHomeomorph H α hα hU).symm).trans (eU.prod eL)

#print axioms signedRayOpenProduct


theorem signedRayOpenProduct_source (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) :
    (signedRayOpenProduct H α hα hU z₀).source = {z | z.val.proj ∈ U} := by
  simp [signedRayOpenProduct,puncturedOpenOver]
  exact fun _ _ => ⟨mem_univ _,mem_univ _⟩

theorem signedRayOpenProduct_target (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) :
    (signedRayOpenProduct H α hα hU z₀).target = U ×ˢ {t : ℝ | t ≠ 0} := by
  simp [signedRayOpenProduct,OpenPartialHomeomorph.transHomeomorph_target]

#print axioms signedRayOpenProduct_source
#print axioms signedRayOpenProduct_target


theorem signedRayOpenProduct_apply (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) (z : PuncturedOver H U) :
    signedRayOpenProduct H α hα hU z₀ z.val =
      (z.val.val.proj,(localSignedScale H α hα hU z : ℝ)) := by
  let S := puncturedOpenOver H hU
  let eS := S.openPartialHomeomorphSubtypeCoe ⟨z₀⟩
  have hz : z ∈ eS.source := by
    dsimp [eS]
    exact mem_univ (z : S)
  have he : eS.symm z.val = z := by
    change eS.symm (eS z) = z
    exact eS.left_inv hz
  change (((localSignedRayHomeomorph H α hα hU).symm (eS.symm z.val)).1.val,
      ((localSignedRayHomeomorph H α hα hU).symm (eS.symm z.val)).2.val) = _
  rw [he]
  rfl

#print axioms signedRayOpenProduct_apply


/-- Model chart for the actual punctured space from the independent base chart
and signed scalar read off in the ambient cotangent bundle. -/
def signedRayModelChartAt (H : ContactStructure E M) (z : Punctured H) :
    OpenPartialHomeomorph (Punctured H) (E × ℝ) := by
  let h := H.locally_defined z.val.proj
  let U := h.choose
  let hU := h.choose_spec.1
  let hz := h.choose_spec.2.1
  let α := h.choose_spec.2.2.choose
  let hα := h.choose_spec.2.2.choose_spec
  exact (signedRayOpenProduct H α hα hU ⟨z,hz⟩).trans
    ((chartAt E z.val.proj).prod (OpenPartialHomeomorph.refl ℝ))

theorem mem_signedRayModelChartAt_source (H : ContactStructure E M) (z : Punctured H) :
    z ∈ (signedRayModelChartAt H z).source := by
  let h := H.locally_defined z.val.proj
  let U := h.choose
  let hU := h.choose_spec.1
  let hz := h.choose_spec.2.1
  let α := h.choose_spec.2.2.choose
  let hα := h.choose_spec.2.2.choose_spec
  let e := signedRayOpenProduct H α hα hU ⟨z,hz⟩
  change z ∈ (e.trans ((chartAt E z.val.proj).prod (OpenPartialHomeomorph.refl ℝ))).source
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_,?_⟩
  · change z ∈ (signedRayOpenProduct H α hα hU ⟨z,hz⟩).source
    rw [signedRayOpenProduct_source]
    exact hz
  · change signedRayOpenProduct H α hα hU ⟨z,hz⟩ z ∈
      ((chartAt E z.val.proj).prod (OpenPartialHomeomorph.refl ℝ)).source
    rw [signedRayOpenProduct_apply H α hα hU ⟨z,hz⟩ ⟨z,hz⟩]
    exact ⟨mem_chart_source E z.val.proj, mem_univ _⟩

/-- Topological charted space on the actual subtype; this is not an assertion
that the atlas is smoothly compatible. -/
@[reducible] def puncturedSignedChartedSpace (H : ContactStructure E M) :
    ChartedSpace (E × ℝ) (Punctured H) where
  atlas := Set.range (signedRayModelChartAt H)
  chartAt := signedRayModelChartAt H
  mem_chart_source := mem_signedRayModelChartAt_source H
  chart_mem_atlas z := ⟨z,rfl⟩

#print axioms puncturedSignedChartedSpace

end CannasHarness.Smooth.Ch11ContactAnnihilator

