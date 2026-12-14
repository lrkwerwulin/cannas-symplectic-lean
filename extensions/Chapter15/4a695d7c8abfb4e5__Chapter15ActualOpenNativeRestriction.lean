import CannasHarness.Chapter14ActualNativeBarScalarPullback
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! Actual open inclusions on the inherited manifold charts: their
central map has the identity germ, hence their native tangent
derivative is the identity. This identifies genuine form pullback
with restriction of the same literal fiber. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1730000
noncomputable section

open Set Function Filter ChartedSpace TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter14ActualComplexification

section Geometric
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
local notation "IR" => 𝓘(ℝ,E)

omit [NormedSpace ℝ E] in
theorem cx_open_subtype_chart_map_id_on_target (U : Opens M) (a : U) :
    EqOn (cxActualMapInCharts E U E M (Subtype.val : U → M) a a.val)
      (id : E → E) (chartAt E a).target := by
  intro y hy
  let e := chartAt E (a : M)
  have hz : y ∈ (e.subtypeRestr ⟨a⟩).target := hy
  have hs : (Subtype.val ∘ (e.subtypeRestr ⟨a⟩).symm) y = e.symm y :=
    e.subtypeRestr_symm_apply ⟨a⟩ hz
  change e ((Subtype.val ∘ (e.subtypeRestr ⟨a⟩).symm) y) = y
  rw [hs,e.right_inv (e.subtypeRestr_target_subset ⟨a⟩ hz)]

theorem cx_open_subtype_chart_fderiv_id (U : Opens M) (a : U) (z : E)
    (hz : z ∈ (chartAt E a).target) :
    fderiv ℝ (cxActualMapInCharts E U E M (Subtype.val : U → M) a a.val) z =
      ContinuousLinearMap.id ℝ E := by
  have hg := (cx_open_subtype_chart_map_id_on_target E M U a).eventuallyEq_of_mem
    ((chartAt E a).open_target.mem_nhds hz)
  exact (hg.fderiv_eq (𝕜 := ℝ)).trans fderiv_id

private theorem cx_open_mfderiv_from_chart_id_germ {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
    (g : X → Y) (x : X) (hg : MDifferentiableAt IR IR g x)
    (heq : cxActualMapInCharts E X E Y g x (g x) =ᶠ[𝓝 (chartAt E x x)] id) :
    (mfderiv IR IR g x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  have h := (heq.fderiv_eq (𝕜 := ℝ)).trans fderiv_id
  rw [mfderiv,if_pos hg,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  exact h

theorem cx_open_subtype_native_mfderiv_id (U : Opens M) (x : U) :
    (mfderiv IR IR (Subtype.val : U → M) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  have hs : ContMDiff IR IR ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  exact cx_open_mfderiv_from_chart_id_germ E (Subtype.val : U → M) x
    ((hs x).mdifferentiableAt (by simp))
    ((cx_open_subtype_chart_map_id_on_target E M U x).eventuallyEq_of_mem
      ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source (mem_chart_source E x))))

theorem cx_open_relative_native_mfderiv_id {U V : Opens M} (hUV : U ≤ V) (x : U) :
    (mfderiv IR IR (Opens.inclusion hUV : U → V) x : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
  let i : U → V := Opens.inclusion hUV
  let e := chartAt E (i x)
  have hs : ContMDiff IR IR ∞ i := contMDiff_inclusion hUV
  have hz : chartAt E x x = e (i x) := rfl
  have h1 : i ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x x)] e.symm := by
    rw [hz]
    exact (Opens.chartAt_inclusion_symm_eventuallyEq (H := E) hUV (x := x)).symm
  have h2 : e.target ∈ 𝓝 (chartAt E x x) := by
    rw [hz]
    exact e.open_target.mem_nhds (e.map_source (mem_chart_source E (i x)))
  apply cx_open_mfderiv_from_chart_id_germ E i x ((hs x).mdifferentiableAt (by simp))
  filter_upwards [h1,h2] with z h hz'
  change e ((i ∘ (chartAt E x).symm) z) = z
  rw [h,e.right_inv hz']

private theorem cx_open_same_model_pull_readout {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
    (g : X → Y) (hg : ∀ x, (mfderiv IR IR g x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E)
    {k : ℕ} (w : cxNativeAltField E Y k) :
    cxNativeFieldPull E X E Y g w = (fun x => w (g x)) := by
  funext x
  change cxAltRealPull (mfderiv IR IR g x).toLinearMap (w (g x)) = w (g x)
  rw [hg]
  change cxAltRealPull (LinearMap.id : E →ₗ[ℝ] E) (w (g x)) = w (g x)
  rw [cx_alt_real_pull_id,LinearMap.id_apply]

theorem cx_open_subtype_literal_native_pull {k : ℕ} (U : Opens M) (w : cxNativeAltField E M k) :
    cxNativeFieldPull E U E M (Subtype.val : U → M) w = fun x => w x.val :=
  cx_open_same_model_pull_readout E (Subtype.val : U → M) (cx_open_subtype_native_mfderiv_id E M U) w

theorem cx_open_relative_literal_native_pull {k : ℕ} {U V : Opens M} (hUV : U ≤ V)
    (w : cxNativeAltField E V k) :
    cxNativeFieldPull E U E V (Opens.inclusion hUV : U → V) w = fun x => w (Opens.inclusion hUV x) :=
  cx_open_same_model_pull_readout E (Opens.inclusion hUV : U → V)
    (cx_open_relative_native_mfderiv_id E M hUV) w

end Geometric

section MatchingChart
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_open_subtype_native_chart_readout_eq {k : ℕ} (U : Opens M) (a : U)
    (w : cxNativeAltField E M k) (z : E) (hz : z ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E U a (fun x => w x.val) z =
      cxActualAtlasFormInChart E M a.val w z := by
  let i : U → M := Subtype.val
  let x := (chartAt E a).symm z
  have ha : x ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have ha' : x.val ∈ (chartAt E a.val).source := by
    change x ∈ ((chartAt E a.val).subtypeRestr ⟨a⟩).source at ha
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at ha
  have hP := cx_actual_native_pullback_in_charts E U E M i contMDiff_subtype_val w a x a.val ha ha'
  have hz' : chartAt E a x = z := (chartAt E a).right_inv hz
  have hz'' : chartAt E a.val x.val = z := hz'
  have hP' : cxActualAtlasFormInChart E U a (cxNativeFieldPull E U E M i w) (chartAt E a x) =
      cxAltRealPull (fderiv ℝ (cxActualMapInCharts E U E M i a a.val)
          (chartAt E a x)).toLinearMap (cxActualAtlasFormInChart E M a.val w (chartAt E a.val x.val)) := hP
  simp only [hz',hz''] at hP'
  rw [cx_open_subtype_chart_fderiv_id E M U a z hz] at hP'
  change cxActualAtlasFormInChart E U a (cxNativeFieldPull E U E M (Subtype.val : U → M) w) z =
    cxAltRealPull (LinearMap.id : E →ₗ[ℝ] E) (cxActualAtlasFormInChart E M a.val w z) at hP'
  rw [cx_alt_real_pull_id,LinearMap.id_apply,cx_open_subtype_literal_native_pull] at hP'
  exact hP'

end MatchingChart

#print axioms cx_open_subtype_chart_map_id_on_target
#print axioms cx_open_subtype_native_mfderiv_id
#print axioms cx_open_relative_native_mfderiv_id
#print axioms cx_open_subtype_literal_native_pull
#print axioms cx_open_relative_literal_native_pull
#print axioms cx_open_subtype_native_chart_readout_eq

end CannasHarness.Chapter14ActualComplexification
