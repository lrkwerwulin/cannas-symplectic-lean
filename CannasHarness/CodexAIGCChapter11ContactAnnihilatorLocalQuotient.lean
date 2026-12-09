import CannasHarness.CodexAIGCChapter11ContactAnnihilatorTopology

/-!
# Topological quotient of the contact annihilator without coorientation
Cannas da Silva §11.2 Remark 2, printed p.65, PDF73:b001.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped ContDiff Manifold
open Bundle Set Filter Topology

namespace CannasHarness.Smooth.Ch11ContactAnnihilator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private abbrev fromAltLocal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm

/-- Actual cotangent section is smooth at each point where the form is
smooth on an open set; no choice of global defining form is necessary. -/
theorem cotangentSection_contMDiffAt_of_isSmoothOn (α : Form E M 1) {U : Set M}
    (hα : Form.IsSmoothOn α U) (hU : IsOpen U) {p : M} (hp : p ∈ U) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,CotangentModel E) ∞ (cotangentSection α) p := by
  rw [modelWithCornersSelf_prod]
  refine (contMDiffAt_hom_bundle (IB := 𝓘(ℝ,E)) (IM := 𝓘(ℝ,E))
    (n := ∞) (cotangentSection α) (x₀ := p)).mpr ⟨contMDiffAt_id, ?_⟩
  change ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E →L[ℝ] ℝ) ∞
    (fun q ↦ coordinateCovector p (cotangentSection α q)) p
  let c := chartAt E p
  have hcp : p ∈ c.source := mem_chart_source E p
  have hct : c p ∈ c.target := c.map_source hcp
  have hpc : c.symm (c p) ∈ U := (c.left_inv hcp).symm ▸ hp
  have hu : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c p) := inter_mem
    (c.open_target.mem_nhds hct) (c.continuousAt_symm hct (hU.mem_nhds hpc))
  have h1 : ContDiffAt ℝ ∞ (Form.inChart α p) (c p) :=
    (hα p _ ⟨hct, hpc⟩).contDiffAt hu
  have h2 : ContDiff ℝ ∞ (fromAltLocal (E := E)) := fromAltLocal.toContinuousLinearEquiv.contDiff
  have hchart := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p) hcp
  have hh := ((h2.contDiffAt.comp _ h1).contMDiffAt).comp p hchart
  apply hh.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hcp] with q hq
  exact coordinateCovector_section α p q hq

/-- The orbit quotient is canonically homeomorphic to the base even for a
noncoorientable contact distribution. The inverse is continuous because it
is locally represented by the actual cotangent section of a local nonzero
defining form. No smooth structure on the orbit quotient is asserted. -/
def orbitQuotientCanonicalHomeomorph (H : ContactStructure E M) :
    MulAction.orbitRel.Quotient ℝˣ (Punctured H) ≃ₜ M where
  toEquiv := orbitQuotientEquiv H
  continuous_toFun :=
    ((FiberBundle.continuous_proj (E →L[ℝ] ℝ) (CotangentFiber E M)).comp
      continuous_subtype_val).quotient_lift _
  continuous_invFun := by
    change Continuous ((orbitQuotientEquiv H).symm :
      M → MulAction.orbitRel.Quotient ℝˣ (Punctured H))
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨U, hU, hp, α, hα⟩ := H.locally_defined p
    refine (ContinuousOn.continuousAt ?_ (hU.mem_nhds hp))
    rw [continuousOn_iff_continuous_restrict]
    have hloc (x : U) : cotangentSection α x.val ∈ puncturedSet H := by
      intro v
      exact ((hα.2 x.val x.property).2 v).trans
        (congrArg (fun z : ℝ ↦ z = 0) (covector_apply α x.val v).symm).to_iff
    let sectionMap (x : U) : Punctured H := ⟨cotangentSection α x.val, hloc x⟩
    have hcont : Continuous (fun x : U ↦ cotangentSection α x.val) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (cotangentSection_contMDiffAt_of_isSmoothOn α hα.1 hU x.property).continuousAt.comp
        continuousAt_subtype_val
    have hc : Continuous sectionMap := hcont.subtype_mk _
    have he : U.restrict ((orbitQuotientEquiv H).symm :
        M → MulAction.orbitRel.Quotient ℝˣ (Punctured H)) =
        (fun p : U ↦ Quotient.mk _ (sectionMap p)) := by
      funext x
      apply (orbitQuotientEquiv H).injective
      exact (orbitQuotientEquiv H).apply_symm_apply x.val
    rw [he]
    exact continuous_quotient_mk'.comp hc

section Pullback

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace F X]

/-- A smooth parametrized scalar multiple of a smooth one-form, considered
as an actual map to the ambient cotangent bundle. -/
theorem rayPoint_param_contMDiffAt (α : Form E M 1) (hα : Form.IsSmooth α)
    (p : X → M) (t : X → ℝ) (x : X)
    (hp : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ p x)
    (ht : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ t x) :
    ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,CotangentModel E) ∞ (fun y ↦ rayPoint α (p y) (t y)) x := by
  rw [modelWithCornersSelf_prod]
  refine (contMDiffAt_hom_bundle (IB := 𝓘(ℝ,E)) (IM := 𝓘(ℝ,F))
    (n := ∞) (fun y ↦ rayPoint α (p y) (t y)) (x₀ := x)).mpr ⟨hp, ?_⟩
  change ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E →L[ℝ] ℝ) ∞
    (fun y ↦ coordinateCovector (p x) (rayPoint α (p y) (t y))) x
  have hsec := cotangentSection_contMDiff α hα (p x)
  rw [modelWithCornersSelf_prod] at hsec
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E →L[ℝ] ℝ) ∞
      (fun q ↦ coordinateCovector (p x) (cotangentSection α q)) (p x) :=
    ((contMDiffAt_hom_bundle (IB := 𝓘(ℝ,E)) (IM := 𝓘(ℝ,E))
      (n := ∞) (cotangentSection α) (x₀ := p x)).mp hsec).2
  apply (ht.smul (hc.comp x hp)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y ↦
    coordinateCovector_smul (p x) (p y) (t y) (covector α (p y))

/-- Pulling back the genuine tautological form along a scaled covector
section is the original form pulled back along the base map, times the scalar.
The result applies in particular to the exponential positive-ray parametrization,
without placing an unverified manifold structure on the annihilator subtype. -/
theorem rayPoint_pullback_tautological (α : Form E M 1) (hα : Form.IsSmooth α)
    (p : X → M) (t : X → ℝ)
    (hp : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ p)
    (ht : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ t) :
    Form.pullback (E := F) (fun y ↦ rayPoint α (p y) (t y)) (tautologicalForm (E := E) (M := M)) =
      fun x ↦ t x • Form.pullback (E := F) p α x := by
  funext x
  ext v
  let g : X → CotangentBundle E M := fun y ↦ rayPoint α (p y) (t y)
  let pr : CotangentBundle E M → M := fun z ↦ z.proj
  have hg : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,CotangentModel E) g x :=
    (rayPoint_param_contMDiffAt α hα p t x (hp x) (ht x)).mdifferentiableAt (by simp)
  have hpr : MDifferentiableAt 𝓘(ℝ,CotangentModel E) 𝓘(ℝ,E) pr (g x) := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_proj (CotangentFiber E M) (n := (∞ : WithTop ℕ∞))).mdifferentiable
      (by simp) (g x)
  have hc := mfderiv_comp_apply x hpr hg (v 0)
  change (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p x) (v 0) =
    (mfderiv 𝓘(ℝ,CotangentModel E) 𝓘(ℝ,E) pr (g x))
     ((mfderiv 𝓘(ℝ,F) 𝓘(ℝ,CotangentModel E) g x) (v 0)) at hc
  change t x * covector α (p x)
    ((mfderiv 𝓘(ℝ,CotangentModel E) 𝓘(ℝ,E) pr (g x))
     ((mfderiv 𝓘(ℝ,F) 𝓘(ℝ,CotangentModel E) g x) (v 0))) = _
  rw [← hc, covector_apply]
  change t x * (α (p x)) ![(mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p x) (v 0)] =
    t x * (α (p x)) (fun i ↦ (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p x) (v i))
  congr 2
  funext i
  fin_cases i; rfl

end Pullback

end CannasHarness.Smooth.Ch11ContactAnnihilator
