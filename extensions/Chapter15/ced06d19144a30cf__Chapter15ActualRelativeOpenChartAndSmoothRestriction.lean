import CannasHarness.Chapter15ActualOpenNativeRestriction
import CannasHarness.Chapter14ActualComplexAtlasSmoothTypeSplit

/-! Smooth coefficient restriction on the literal inherited atlas,
including two nested opens. Equality is on the actual chart targets,
not an equality of total chart inverses outside their domains. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1480000
noncomputable section

open Set Function Filter ChartedSpace TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter14ActualComplexification

section Geometry
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

omit [NormedSpace ℝ E] in
theorem cx_open_subtype_chart_target_subset (U : Opens M) (a : U) :
    (chartAt E a).target ⊆ (chartAt E a.val).target :=
  (chartAt E a.val).subtypeRestr_target_subset ⟨a⟩

omit [NormedSpace ℝ E] in
theorem cx_open_relative_chart_target_subset {U V : Opens M} (hUV : U ≤ V) (a : U) :
    (chartAt E a).target ⊆ (chartAt E (Opens.inclusion hUV a)).target := by
  intro z hz
  let e := chartAt E a.val
  let x := (chartAt E a).symm z
  let i : U → V := Opens.inclusion hUV
  have hx : x ∈ (e.subtypeRestr ⟨a⟩).source := (chartAt E a).map_target hz
  have hs : x.val ∈ e.source := by
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at hx
  have hz' : e x.val = z := (chartAt E a).right_inv hz
  rw [← hz']
  exact e.map_subtype_source ⟨i a⟩ (x := i x) hs

omit [NormedSpace ℝ E] in
theorem cx_open_relative_chart_map_id_on_target {U V : Opens M} (hUV : U ≤ V) (a : U) :
    EqOn (cxActualMapInCharts E U E V (Opens.inclusion hUV : U → V) a (Opens.inclusion hUV a))
      (id : E → E) (chartAt E a).target := by
  intro z hz
  let i : U → V := Opens.inclusion hUV
  have hi : (chartAt E (i a)).symm z = (i ∘ (chartAt E a).symm) z :=
    (chartAt E a.val).subtypeRestr_symm_eqOn_of_le ⟨a⟩ ⟨i a⟩ hUV hz
  change chartAt E (i a) ((i ∘ (chartAt E a).symm) z) = z
  rw [← hi]
  exact (chartAt E (i a)).right_inv (cx_open_relative_chart_target_subset E M hUV a hz)

theorem cx_open_relative_chart_fderiv_id {U V : Opens M} (hUV : U ≤ V) (a : U)
    (z : E) (hz : z ∈ (chartAt E a).target) :
    fderiv ℝ (cxActualMapInCharts E U E V (Opens.inclusion hUV : U → V) a (Opens.inclusion hUV a)) z =
      ContinuousLinearMap.id ℝ E := by
  have he := (cx_open_relative_chart_map_id_on_target E M hUV a).eventuallyEq_of_mem
    ((chartAt E a).open_target.mem_nhds hz)
  exact (he.fderiv_eq (𝕜 := ℝ)).trans fderiv_id

end Geometry

section Smooth
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ} {r : ℕ∞ω}

theorem cx_open_relative_native_chart_readout_eq {U V : Opens M} (hUV : U ≤ V) (a : U)
    (w : cxNativeAltField E V k) (z : E) (hz : z ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E U a (fun x => w (Opens.inclusion hUV x)) z =
      cxActualAtlasFormInChart E V (Opens.inclusion hUV a) w z := by
  let i : U → V := Opens.inclusion hUV
  let x := (chartAt E a).symm z
  have ha : x ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have hs : x.val ∈ (chartAt E a.val).source := by
    change x ∈ ((chartAt E a.val).subtypeRestr ⟨a⟩).source at ha
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at ha
  have hb : i x ∈ (chartAt E (i a)).source := by
    change i x ∈ ((chartAt E a.val).subtypeRestr ⟨i a⟩).source
    rwa [OpenPartialHomeomorph.subtypeRestr_source]
  have H := cx_actual_native_pullback_in_charts E U E V i (contMDiff_inclusion hUV)
    w a x (i a) ha hb
  have hza : chartAt E a x = z := (chartAt E a).right_inv hz
  have hzb : chartAt E (i a) (i x) = z := hza
  rw [hza,hzb] at H
  change cxActualAtlasFormInChart E U a
      (cxNativeFieldPull E U E V (Opens.inclusion hUV : U → V) w) z =
    cxAltRealPull (fderiv ℝ (cxActualMapInCharts E U E V (Opens.inclusion hUV : U → V)
      a (Opens.inclusion hUV a)) z).toLinearMap
      (cxActualAtlasFormInChart E V (Opens.inclusion hUV a) w z) at H
  rw [cx_open_relative_chart_fderiv_id E M hUV a z hz] at H
  change _ = cxAltRealPull (LinearMap.id : E →ₗ[ℝ] E)
    (cxActualAtlasFormInChart E V (Opens.inclusion hUV a) w z) at H
  rw [cx_alt_real_pull_id,LinearMap.id_apply,cx_open_relative_literal_native_pull] at H
  exact H

theorem cx_open_subtype_native_coeff_regular (U : Opens M) (w : cxNativeAltField E M k)
    (hw : cxNativeAtlasCoeffRegular E M r w) :
    cxNativeAtlasCoeffRegular E U r (fun x => w x.val) := by
  intro a v
  exact (hw a.val v).congr_mono
    (fun z hz => DFunLike.congr_fun (cx_open_subtype_native_chart_readout_eq E M U a w z hz) v)
    (cx_open_subtype_chart_target_subset E M U a)

theorem cx_open_relative_native_coeff_regular {U V : Opens M} (hUV : U ≤ V)
    (w : cxNativeAltField E V k) (hw : cxNativeAtlasCoeffRegular E V r w) :
    cxNativeAtlasCoeffRegular E U r (fun x => w (Opens.inclusion hUV x)) := by
  intro a v
  exact (hw (Opens.inclusion hUV a) v).congr_mono
    (fun z hz => DFunLike.congr_fun (cx_open_relative_native_chart_readout_eq E M hUV a w z hz) v)
    (cx_open_relative_chart_target_subset E M hUV a)

def cxActualNativeCoeffToOpen (U : Opens M) :
    cxNativeCoeffSections E M r k →ₗ[ℂ] cxNativeCoeffSections E U r k where
  toFun w := ⟨fun x => w.val x.val, cx_open_subtype_native_coeff_regular E M U w.val w.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def cxActualNativeCoeffOpenRestrict {U V : Opens M} (hUV : U ≤ V) :
    cxNativeCoeffSections E V r k →ₗ[ℂ] cxNativeCoeffSections E U r k where
  toFun w := ⟨fun x => w.val (Opens.inclusion hUV x),
    cx_open_relative_native_coeff_regular E M hUV w.val w.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem cx_actual_native_coeff_to_open_is_pull (U : Opens M) (w : cxNativeCoeffSections E M r k) :
    (cxActualNativeCoeffToOpen E M U w).val = cxNativeFieldPull E U E M (Subtype.val : U → M) w.val :=
  (cx_open_subtype_literal_native_pull E M U w.val).symm

theorem cx_actual_native_coeff_open_restrict_is_pull {U V : Opens M} (hUV : U ≤ V)
    (w : cxNativeCoeffSections E V r k) :
    (cxActualNativeCoeffOpenRestrict E M hUV w).val =
      cxNativeFieldPull E U E V (Opens.inclusion hUV : U → V) w.val :=
  (cx_open_relative_literal_native_pull E M hUV w.val).symm

theorem cx_actual_native_coeff_open_restrict_id (U : Opens M) (w : cxNativeCoeffSections E U r k) :
    cxActualNativeCoeffOpenRestrict E M (le_refl U) w = w :=
  Subtype.ext rfl

theorem cx_actual_native_coeff_open_restrict_comp {U V W : Opens M} (hUV : U ≤ V) (hVW : V ≤ W)
    (w : cxNativeCoeffSections E W r k) :
    cxActualNativeCoeffOpenRestrict E M hUV (cxActualNativeCoeffOpenRestrict E M hVW w) =
      cxActualNativeCoeffOpenRestrict E M (hUV.trans hVW) w :=
  Subtype.ext rfl

end Smooth

#print axioms cx_open_subtype_chart_target_subset
#print axioms cx_open_relative_chart_target_subset
#print axioms cx_open_relative_chart_fderiv_id
#print axioms cx_open_relative_native_chart_readout_eq
#print axioms cx_open_subtype_native_coeff_regular
#print axioms cx_open_relative_native_coeff_regular
#print axioms cx_actual_native_coeff_to_open_is_pull
#print axioms cx_actual_native_coeff_open_restrict_is_pull
#print axioms cx_actual_native_coeff_open_restrict_id
#print axioms cx_actual_native_coeff_open_restrict_comp

end CannasHarness.Chapter14ActualComplexification
