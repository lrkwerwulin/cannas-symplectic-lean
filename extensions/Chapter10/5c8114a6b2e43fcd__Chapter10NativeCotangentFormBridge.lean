import CannasHarness.Chapter10GrayNativeAtlasRepair
import CannasHarness.CodexAIGCCotangent
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Native one-forms and genuine smooth cotangent sections

Narrow bridge for Cannas §10.1, print58/PDF66:b002. The coordinate
comparison is rederived using the actual Hom-bundle trivialization.
Both smoothness directions and local defining-form smoothness are proved;
no bundle-chart regularity is supplied as an extra premise.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch10NativeCotangentFormBridge
open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,E →L[ℝ] ℝ)
local notation "IC" => 𝓘(ℝ,CotangentModel E)

def covectorOf (α : Form E M 1) (p : M) : CotangentFiber E M p :=
  show E →L[ℝ] ℝ from unbundleOne (E := E) (show Alt1 E from α p)

def sectionOf (α : Form E M 1) (p : M) : CotangentBundle E M := ⟨p,covectorOf α p⟩

def formOf (s : (p : M) → CotangentFiber E M p) : Form E M 1 := fun p =>
  show Alt1 E from (unbundleOne (E := E)).symm (show E →L[ℝ] ℝ from s p)

theorem covectorOf_eval (α : Form E M 1) (p : M) (v : TangentSpace IE p) :
    covectorOf α p v = Form.eval₁ α p v :=
  unbundleOne_apply (show Alt1 E from α p) (show E from v)

theorem covectorOf_formOf (s : (p : M) → CotangentFiber E M p) (p : M) :
    covectorOf (formOf s) p = s p :=
  (unbundleOne (E := E)).apply_symm_apply (show E →L[ℝ] ℝ from s p)

theorem sectionOf_formOf (s : (p : M) → CotangentFiber E M p) :
    sectionOf (formOf s) = fun p => (⟨p,s p⟩ : CotangentBundle E M) := by
  funext p
  exact congrArg (fun a : CotangentFiber E M p => (⟨p,a⟩ : CotangentBundle E M))
    (covectorOf_formOf s p)

theorem covectorOf_ne_zero_iff (α : Form E M 1) (p : M) :
    covectorOf α p ≠ 0 ↔ α p ≠ 0 := by
  change unbundleOne (E := E) (show Alt1 E from α p) ≠ 0 ↔ (show Alt1 E from α p) ≠ 0
  constructor
  · intro h h0
    apply h
    rw [h0,map_zero]
  · intro h h0
    apply h
    apply (unbundleOne (E := E)).injective
    exact h0.trans (map_zero _).symm

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The genuine native Hom-bundle fibre coordinate. -/
def coordinateCovector (p : M) (z : CotangentBundle E M) : E →L[ℝ] ℝ :=
  ContinuousLinearMap.inCoordinates E (TangentSpace IE) ℝ (Bundle.Trivial M ℝ)
    p z.proj p z.proj z.snd

theorem coordinateCovector_section (α : Form E M 1) (p x : M)
    (hx : x ∈ (chartAt E p).source) :
    coordinateCovector p (sectionOf α x) = chartCovector α p (chartAt E p x) := by
  have hd : (trivializationAt E (TangentSpace IE) p).symmL ℝ x =
      mfderiv IE IE (chartAt E p).symm (chartAt E p x) := by
    simpa only [extChartAt_coe_symm,extChartAt_coe,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,range_id,mfderivWithin_univ,Function.comp_id,Function.id_comp] using
      (TangentBundle.symmL_trivializationAt (I := IE) hx)
  change ContinuousLinearMap.inCoordinates E (TangentSpace IE) ℝ (Bundle.Trivial M ℝ)
    p x p x (covectorOf α x) = _
  rw [ContinuousLinearMap.inCoordinates,hd]
  ext u
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ x
    (covectorOf α x (mfderiv IE IE (chartAt E p).symm (chartAt E p x) u)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization,covectorOf_eval,chartCovector_eval]
  rw [(chartAt E p).left_inv hx]
  rfl

/-- A form smooth on an open set is a genuinely smooth cotangent
section at every point of that set. -/
theorem sectionOf_contMDiffAt_of_isSmoothOn (α : Form E M 1) {U : Set M}
    (hα : α.IsSmoothOn U) (hU : IsOpen U) {p : M} (hp : p ∈ U) :
    ContMDiffAt IE IC ∞ (sectionOf α) p := by
  rw [modelWithCornersSelf_prod]
  refine (contMDiffAt_hom_bundle (IB := IE) (IM := IE)
    (n := ∞) (sectionOf α) (x₀ := p)).mpr ⟨contMDiffAt_id,?_⟩
  change ContMDiffAt IE ID ∞ (fun x => coordinateCovector p (sectionOf α x)) p
  let e := chartAt E p
  have hs : p ∈ e.source := mem_chart_source E p
  have ht : e p ∈ e.target := e.map_source hs
  have hd : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have he : e.symm (e p) ∈ U := (e.left_inv hs).symm ▸ hp
  have h1 : ContDiffAt ℝ ∞ (Form.inChart α p) (e p) :=
    (hα p).contDiffAt (hd.mem_nhds ⟨ht,he⟩)
  have h2 : ContDiff ℝ ∞ (unbundleOne (E := E)) := (unbundleOne (E := E)).contDiff
  have hchart : ContMDiffAt IE IE ∞ e p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hs
  have hh := ((h2.contDiffAt.comp _ h1).contMDiffAt).comp p hchart
  apply hh.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hs] with x hx
  exact coordinateCovector_section α p x hx

/-- The same native smoothness on an entire local defining domain. -/
theorem sectionOf_contMDiffOn_of_isSmoothOn (α : Form E M 1) {U : Set M}
    (hα : α.IsSmoothOn U) (hU : IsOpen U) :
    ContMDiffOn IE ((IE).prod ID) ∞ (sectionOf α) U := by
  rw [← modelWithCornersSelf_prod]
  exact fun p hp => (sectionOf_contMDiffAt_of_isSmoothOn α hα hU hp).contMDiffWithinAt

/-- Every genuinely smooth native cotangent section yields the same
native smooth one-form, including all actual chart transitions. -/
theorem isSmooth_of_sectionOf_contMDiff (α : Form E M 1)
    (hα : ContMDiff IE IC ∞ (sectionOf α)) : α.IsSmooth := by
  intro p y hy
  let e := chartAt E p
  let x := e.symm y
  let c := trivializationAt (E →L[ℝ] ℝ) (CotangentFiber E M) p
  have hx : x ∈ e.source := e.map_target hy
  have hb : x ∈ c.baseSet := by
    simpa [c,hom_trivializationAt,TangentBundle.trivializationAt_baseSet] using hx
  have hs : ContMDiffAt IE ((IE).prod ID) ∞ (sectionOf α) x := by
    rw [← modelWithCornersSelf_prod]
    exact hα x
  have hc := (c.contMDiffAt_section_iff hb).mp hs
  change ContMDiffAt IE ID ∞ (fun z => coordinateCovector p (sectionOf α z)) x at hc
  have hInv : ContMDiffAt IE IE ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have hK := (hc.comp y hInv).contDiffAt
  have hBack : ContDiff ℝ ∞ (unbundleOne (E := E)).symm :=
    (unbundleOne (E := E)).symm.contDiff
  have hAlt := hBack.contDiffAt.comp y hK
  apply (hAlt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [e.open_target.mem_nhds hy] with u hu
  have he := coordinateCovector_section α p (e.symm u) (e.map_target hu)
  rw [e.right_inv hu] at he
  exact ((congrArg (unbundleOne (E := E)).symm he).trans
    ((unbundleOne (E := E)).symm_apply_apply (Form.inChart α p u))).symm

#print axioms sectionOf_contMDiffAt_of_isSmoothOn
#print axioms isSmooth_of_sectionOf_contMDiff
end CannasHarness.Smooth.Ch10NativeCotangentFormBridge
