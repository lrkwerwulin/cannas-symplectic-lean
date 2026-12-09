import CannasHarness.CodexAIGCChapter11ContactAnnihilatorSignedCharts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold Topology
open Bundle Set Filter
namespace CannasHarness.Smooth.Ch11ContactAnnihilator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IMdl" => 𝓘(ℝ,E)
local notation "PMdl" => 𝓘(ℝ,E × ℝ)
local notation "CT" => CotangentBundle E M
local notation "JMdl" => 𝓘(ℝ,CotangentModel E)
local instance (priority := 10) smoothSignedProductCharts : ChartedSpace (E × ℝ) (M × ℝ) := by
  change ChartedSpace (ModelProd E ℝ) (M × ℝ)
  infer_instance

/-- Concrete product chart recentered only in the original base manifold. -/
def signedRayCoordinateChart (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) (a : M) : OpenPartialHomeomorph (Punctured H) (E × ℝ) :=
  (signedRayOpenProduct H α hα hU z₀).trans
    ((chartAt E a).prod (OpenPartialHomeomorph.refl ℝ))

theorem signedRayCoordinateChart_source (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) (a : M) (z : Punctured H)
    (hz : z ∈ (signedRayCoordinateChart H α hα hU z₀ a).source) :
    z.val.proj ∈ U ∧ z.val.proj ∈ (chartAt E a).source := by
  change z ∈ ((signedRayOpenProduct H α hα hU z₀).trans
    ((chartAt E a).prod (OpenPartialHomeomorph.refl ℝ))).source at hz
  rw [OpenPartialHomeomorph.trans_source,signedRayOpenProduct_source] at hz
  have hp : z.val.proj ∈ U := hz.1
  have hh := hz.2
  change signedRayOpenProduct H α hα hU z₀ z ∈
    ((chartAt E a).prod (OpenPartialHomeomorph.refl ℝ)).source at hh
  rw [signedRayOpenProduct_apply H α hα hU z₀ ⟨z,hp⟩] at hh
  exact ⟨hp,hh.1⟩

theorem signedRayCoordinateChart_apply (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) (a : M) (z : PuncturedOver H U) :
    signedRayCoordinateChart H α hα hU z₀ a z.val =
      (chartAt E a z.val.val.proj,(localSignedScale H α hα hU z : ℝ)) := by
  change ((chartAt E a).prod (OpenPartialHomeomorph.refl ℝ)) (signedRayOpenProduct H α hα hU z₀ z.val) = _
  rw [signedRayOpenProduct_apply H α hα hU z₀ z]
  rfl

/-- The inverse model chart is literally the signed ray in the ambient cotangent bundle. -/
theorem signedRayCoordinateChart_symm_val (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) (a : M) (y : E × ℝ)
    (hy : y ∈ (signedRayCoordinateChart H α hα hU z₀ a).target) :
    ((signedRayCoordinateChart H α hα hU z₀ a).symm y).val =
      rayPoint α ((chartAt E a).symm y.1) y.2 := by
  let e := signedRayCoordinateChart H α hα hU z₀ a
  let z := e.symm y
  have hz : z ∈ e.source := e.symm.map_source hy
  obtain ⟨hp,hc⟩ := signedRayCoordinateChart_source H α hα hU z₀ a z hz
  have he := e.right_inv hy
  rw [signedRayCoordinateChart_apply H α hα hU z₀ a ⟨z,hp⟩] at he
  have hb : z.val.proj = (chartAt E a).symm y.1 := by
    have ht := congrArg (fun u : E × ℝ => u.1) he
    exact ((chartAt E a).left_inv hc).symm.trans (congrArg (chartAt E a).symm ht)
  have hs : (localSignedScale H α hα hU ⟨z,hp⟩ : ℝ) = y.2 := congrArg Prod.snd he
  rw [← hb, ← hs]
  exact (localSignedScale_realizes H α hα hU ⟨z,hp⟩).symm

#print axioms signedRayCoordinateChart_source
#print axioms signedRayCoordinateChart_apply
#print axioms signedRayCoordinateChart_symm_val

/-- The forward model coordinate admits a genuinely smooth ambient extension
near each point on the chart source. The extension need not map ambient
cotangent points into the punctured bundle. -/
theorem signedRayCoordinateChart_has_ambientExtension (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) (a : M) (z : Punctured H)
    (hz : z ∈ (signedRayCoordinateChart H α hα hU z₀ a).source) :
    ∃ g : CT → E × ℝ, ContMDiffAt JMdl PMdl ∞ g z.val ∧
      ∀ᶠ w in 𝓝 z, g w.val = signedRayCoordinateChart H α hα hU z₀ a w := by
  obtain ⟨hp,hc⟩ := signedRayCoordinateChart_source H α hα hU z₀ a z hz
  obtain ⟨v,hv,hs,_,_⟩ := signedRayRatio_exists_at_punctured H α hα hU z hp
  let p := z.val.proj
  let g : CT → E × ℝ := fun w =>
     (chartAt E a w.proj,signedRayRatio α p v w)
  have hπ : ContMDiff JMdl IMdl ∞ (fun w : CT ↦ w.proj) := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.contMDiff_proj (CotangentFiber E M)
  have hb : ContMDiffAt IMdl IMdl ∞ (chartAt E a) p :=
    (contMDiffOn_chart (I := IMdl) _ hc).contMDiffAt ((chartAt E a).open_source.mem_nhds hc)
  refine ⟨g,?_,?_⟩
  · have hl : ContMDiffAt IMdl PMdl ∞ (ContinuousLinearMap.inl ℝ E ℝ) (chartAt E a p) :=
      (ContinuousLinearMap.inl ℝ E ℝ).contDiff.contDiffAt.contMDiffAt
    have hr : ContMDiffAt 𝓘(ℝ,ℝ) PMdl ∞ (ContinuousLinearMap.inr ℝ E ℝ)
        (signedRayRatio α p v z.val) :=
      (ContinuousLinearMap.inr ℝ E ℝ).contDiff.contDiffAt.contMDiffAt
    have hh := (hl.comp z.val (hb.comp z.val (hπ z.val))).add (hr.comp z.val hs)
    convert hh using 1
    funext x
    apply Prod.ext <;> simp [g,Function.comp_apply]
  · have hd := definingForm_coordinateEvaluation_smoothAt α hα.1 hU hp v
    have hcont : Continuous (fun w : Punctured H => w.val.proj) :=
      (FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).comp continuous_subtype_val
    filter_upwards [hcont.continuousAt.eventually (hU.mem_nhds hp),
      hcont.continuousAt.eventually (hd.continuousAt.eventually_ne hv)] with w hw hden
    rw [signedRayCoordinateChart_apply H α hα hU z₀ a ⟨w,hw⟩]
    exact Prod.ext rfl (localSignedScale_eq_ratio H α hα hU ⟨w,hw⟩ p v hden).symm

/-- The actual inverse model chart admits the smooth signed-ray ambient
realization on its open target. -/
theorem signedRayCoordinateChart_symm_ambientSmooth (H : ContactStructure E M) (α : Form E M 1)
    {U : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (z₀ : PuncturedOver H U) (a : M) (y : E × ℝ)
    (hy : y ∈ (signedRayCoordinateChart H α hα hU z₀ a).target) :
    ContMDiffAt PMdl JMdl ∞ (fun v => ((signedRayCoordinateChart H α hα hU z₀ a).symm v).val) y := by
  let e := signedRayCoordinateChart H α hα hU z₀ a
  let z := e.symm y
  have hz : z ∈ e.source := e.symm.map_source hy
  obtain ⟨hp,hc⟩ := signedRayCoordinateChart_source H α hα hU z₀ a z hz
  have he := e.right_inv hy
  change signedRayCoordinateChart H α hα hU z₀ a z = y at he
  rw [signedRayCoordinateChart_apply H α hα hU z₀ a ⟨z,hp⟩] at he
  have ht := congrArg (fun u : E × ℝ => u.1) he
  have hy₁ : y.1 ∈ (chartAt E a).target := ht ▸ (chartAt E a).map_source hc
  have hb : (chartAt E a).symm y.1 = z.val.proj := by
    rw [← ht,(chartAt E a).left_inv hc]
  let k : E × ℝ → M × ℝ := fun w => ((chartAt E a).symm w.1,w.2)
  have hk : ContMDiffAt PMdl PMdl ∞ k y := by
    have hs : ContMDiffAt IMdl IMdl ∞ (chartAt E a).symm y.1 :=
      (contMDiffOn_chart_symm (I := IMdl) (n := ∞) _ hy₁).contMDiffAt ((chartAt E a).open_target.mem_nhds hy₁)
    have hfst : ContMDiffAt PMdl IMdl ∞ (fun v : E × ℝ => v.1) y :=
      (ContinuousLinearMap.fst ℝ E ℝ).contDiff.contDiffAt.contMDiffAt
    have hsnd : ContMDiffAt PMdl 𝓘(ℝ,ℝ) ∞ (fun v : E × ℝ => v.2) y :=
      (ContinuousLinearMap.snd ℝ E ℝ).contDiff.contDiffAt.contMDiffAt
    have hh := (hs.comp y hfst).prodMk hsnd
    rw [← modelWithCornersSelf_prod] at hh
    exact hh
  have hw : (k y).1 ∈ U := by
    change (chartAt E a).symm y.1 ∈ U
    rw [hb]
    exact hp
  have h := (signedRayParam_contMDiffAt α hα.1 hU (k y) hw).comp y hk
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hy] with w hw
  exact signedRayCoordinateChart_symm_val H α hα hU z₀ a w hw

#print axioms signedRayCoordinateChart_has_ambientExtension
#print axioms signedRayCoordinateChart_symm_ambientSmooth


/-- Actual pair of signed charts, transitions smooth on their genuine common domain. -/
theorem signedRayCoordinateChart_transition_smooth (H : ContactStructure E M) (α β : Form E M 1)
    {U V : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hβ : IsDefiningFormOn H.hyperplanes β V)
    (hU : IsOpen U) (hV : IsOpen V) (z₀ : PuncturedOver H U) (w₀ : PuncturedOver H V) (a b : M) :
    let e := signedRayCoordinateChart H α hα hU z₀ a
    let f := signedRayCoordinateChart H β hβ hV w₀ b
    ContDiffOn ℝ ∞ (e.symm ≫ₕ f) (e.symm ≫ₕ f).source := by
  dsimp only
  let e := signedRayCoordinateChart H α hα hU z₀ a
  let f := signedRayCoordinateChart H β hβ hV w₀ b
  intro y hy
  change y ∈ (e.symm ≫ₕ f).source at hy
  have hy₁ : y ∈ e.target := hy.1
  have hy₂ : e.symm y ∈ f.source := hy.2
  obtain ⟨g,hg,hge⟩ := signedRayCoordinateChart_has_ambientExtension H β hβ hV w₀ b (e.symm y) hy₂
  have hi := signedRayCoordinateChart_symm_ambientSmooth H α hα hU z₀ a y hy₁
  have hc : ContDiffAt ℝ ∞ (fun w => g (e.symm w).val) y := (hg.comp y hi).contDiffAt
  apply (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hcont : ContinuousAt e.symm y := (e.symm.continuousOn _ hy₁).continuousAt (e.open_target.mem_nhds hy₁)
  filter_upwards [hcont.eventually hge] with w hw
  exact hw.symm

/-- The existing atlas of the actual punctured subspace is a smooth manifold
atlas; no transport from the quotient or from a globally chosen form. -/
theorem puncturedSignedIsManifold (H : ContactStructure E M) :
    letI : ChartedSpace (E × ℝ) (Punctured H) := puncturedSignedChartedSpace H
    IsManifold PMdl ∞ (Punctured H) := by
  letI : ChartedSpace (E × ℝ) (Punctured H) := puncturedSignedChartedSpace H
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e ∈ Set.range (signedRayModelChartAt H) at he
  change f ∈ Set.range (signedRayModelChartAt H) at hf
  obtain ⟨z,rfl⟩ := he
  obtain ⟨w,rfl⟩ := hf
  let h := H.locally_defined z.val.proj
  let j := H.locally_defined w.val.proj
  have hx := signedRayCoordinateChart_transition_smooth H
    h.choose_spec.2.2.choose j.choose_spec.2.2.choose
    h.choose_spec.2.2.choose_spec j.choose_spec.2.2.choose_spec
    h.choose_spec.1 j.choose_spec.1
    ⟨z,h.choose_spec.2.1⟩ ⟨w,j.choose_spec.2.1⟩ z.val.proj w.val.proj
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,preimage_id,range_id,inter_univ,signedRayModelChartAt,signedRayCoordinateChart] using hx

#print axioms signedRayCoordinateChart_transition_smooth
#print axioms puncturedSignedIsManifold


/-- The actual inclusion of the signed annihilator into its ambient
cotangent bundle is smooth for the independently constructed signed atlas. -/
theorem puncturedSignedInclusion_contMDiff (H : ContactStructure E M) :
    letI : ChartedSpace (E × ℝ) (Punctured H) := puncturedSignedChartedSpace H
    ContMDiff PMdl JMdl ∞ (fun z : Punctured H => z.val) := by
  letI : ChartedSpace (E × ℝ) (Punctured H) := puncturedSignedChartedSpace H
  letI : IsManifold PMdl ∞ (Punctured H) := puncturedSignedIsManifold H
  intro z
  let e := chartAt (E × ℝ) z
  let h := H.locally_defined z.val.proj
  let a := signedRayCoordinateChart H h.choose_spec.2.2.choose
    h.choose_spec.2.2.choose_spec h.choose_spec.1 ⟨z,h.choose_spec.2.1⟩ z.val.proj
  have hea : e = a := rfl
  have hz : z ∈ e.source := mem_chart_source (E × ℝ) z
  have h1 : ContMDiffAt PMdl PMdl ∞ e z :=
    (contMDiffOn_chart (I := PMdl) (n := ∞) _ hz).contMDiffAt (e.open_source.mem_nhds hz)
  have ha : e z ∈ a.target := hea ▸ e.map_source hz
  have h2 := signedRayCoordinateChart_symm_ambientSmooth H h.choose_spec.2.2.choose
    h.choose_spec.2.2.choose_spec h.choose_spec.1 ⟨z,h.choose_spec.2.1⟩ z.val.proj (e z) ha
  apply (h2.comp z h1).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  change w.val = (a.symm (e w)).val
  rw [← hea,e.left_inv hw]

#print axioms puncturedSignedInclusion_contMDiff

end CannasHarness.Smooth.Ch11ContactAnnihilator

