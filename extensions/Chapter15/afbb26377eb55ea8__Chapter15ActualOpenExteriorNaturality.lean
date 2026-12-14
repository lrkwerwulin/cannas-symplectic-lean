import CannasHarness.Chapter15ActualRelativeOpenChartAndSmoothRestriction
import CannasHarness.Chapter14ActualNativeSmoothExterior
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Actual matched chart coefficient germs have the same real
Fréchet derivative. Literal signed exterior in each chart therefore
gives the same global smooth native d on an inherited open atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1340000
noncomputable section

open Set Filter ChartedSpace Module TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter14ActualComplexification

section Germ
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} [Fintype κ] {k : ℕ}

/- The real derivative of the full finite coefficient table is germ-local. -/
omit [Fintype κ] in
theorem cx_actual_open_matched_table_fderiv (B : Basis κ ℂ (Cx E))
    (u v : E → ActualAlt (Fin k) (Cx E)) {s : Set E} (hs : IsOpen s)
    (h : EqOn u v s) {z : E} (hz : z ∈ s) :
    cxActualAltTableDerivative B u z = cxActualAltTableDerivative B v z := by
  have H : EqOn (fun y => cxActualAltCoeff B (u y)) (fun y => cxActualAltCoeff B (v y)) s :=
    fun y hy => congrArg (cxActualAltCoeff B) (h hy)
  exact (H.eventuallyEq_of_mem (hs.mem_nhds hz)).fderiv_eq

theorem cx_actual_open_matched_signed_exterior (B : Basis κ ℂ (Cx E))
    (u v : E → ActualAlt (Fin k) (Cx E)) {s : Set E} (hs : IsOpen s)
    (h : EqOn u v s) {z : E} (hz : z ∈ s) :
    cxActualLocalSignedExterior B u z = cxActualLocalSignedExterior B v z := by
  unfold cxActualLocalSignedExterior cxActualComplexAltTableD
  rw [cx_actual_open_matched_table_fderiv E B u v hs h hz]

end Germ

section MatchedAtlas
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ] {k : ℕ}

omit [Fintype κ] in
theorem cx_open_subtype_true_coeff_table_fderiv (B : Basis κ ℂ (Cx E)) (U : Opens M)
    (a : U) (w : cxNativeAltField E M k) {z : E} (hz : z ∈ (chartAt E a).target) :
    cxActualAltTableDerivative B (cxActualAtlasFormInChart E U a (fun x => w x.val)) z =
      cxActualAltTableDerivative B (cxActualAtlasFormInChart E M a.val w) z :=
  cx_actual_open_matched_table_fderiv E B _ _ (chartAt E a).open_target
    (fun y hy => cx_open_subtype_native_chart_readout_eq E M U a w y hy) hz

omit [Fintype κ] in
theorem cx_open_relative_true_coeff_table_fderiv (B : Basis κ ℂ (Cx E)) {U V : Opens M}
    (hUV : U ≤ V) (a : U) (w : cxNativeAltField E V k) {z : E}
    (hz : z ∈ (chartAt E a).target) :
    cxActualAltTableDerivative B
        (cxActualAtlasFormInChart E U a (fun x => w (Opens.inclusion hUV x))) z =
      cxActualAltTableDerivative B (cxActualAtlasFormInChart E V (Opens.inclusion hUV a) w) z :=
  cx_actual_open_matched_table_fderiv E B _ _ (chartAt E a).open_target
    (fun y hy => cx_open_relative_native_chart_readout_eq E M hUV a w y hy) hz

variable [FiniteDimensional ℝ E]

theorem cx_actual_native_d_to_open (U : Opens M) (w : cxNativeCoeffSections E M ∞ k) :
    cxActualNativeSmoothExterior E U (cxActualNativeCoeffToOpen E M U w) =
      cxActualNativeCoeffToOpen E M U (cxActualNativeSmoothExterior E M w) := by
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  let f := cxActualNativeCoeffToOpen E M U w
  let g := cxActualNativeCoeffToOpen E M U (cxActualNativeSmoothExterior E M w)
  obtain ⟨q,_,hq⟩ := cx_actual_smooth_exterior_unique E U B f
  have hg (a : U) (z : E) (hz : z ∈ (chartAt E a).target) :
      cxActualAtlasFormInChart E U a g.val z = cxActualChartSignedExterior E U B a f.val z := by
    calc
      _ = cxActualAtlasFormInChart E M a.val (cxActualNativeSmoothExterior E M w).val z :=
        cx_open_subtype_native_chart_readout_eq E M U a _ z hz
      _ = cxActualChartSignedExterior E M B a.val w.val z :=
        cx_actual_smooth_exterior_true_chart E M B a.val w z
          (cx_open_subtype_chart_target_subset E M U a hz)
      _ = _ := (cx_actual_open_matched_signed_exterior E B _ _ (chartAt E a).open_target
        (fun y hy => cx_open_subtype_native_chart_readout_eq E M U a w.val y hy) hz).symm
  exact (hq _ (fun a z hz => cx_actual_smooth_exterior_true_chart E U B a f z hz)).trans
    (hq g hg).symm

theorem cx_actual_native_d_open_restrict {U V : Opens M} (hUV : U ≤ V)
    (w : cxNativeCoeffSections E V ∞ k) :
    cxActualNativeSmoothExterior E U (cxActualNativeCoeffOpenRestrict E M hUV w) =
      cxActualNativeCoeffOpenRestrict E M hUV (cxActualNativeSmoothExterior E V w) := by
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  let f := cxActualNativeCoeffOpenRestrict E M hUV w
  let g := cxActualNativeCoeffOpenRestrict E M hUV (cxActualNativeSmoothExterior E V w)
  obtain ⟨q,_,hq⟩ := cx_actual_smooth_exterior_unique E U B f
  have hg (a : U) (z : E) (hz : z ∈ (chartAt E a).target) :
      cxActualAtlasFormInChart E U a g.val z = cxActualChartSignedExterior E U B a f.val z := by
    calc
      _ = cxActualAtlasFormInChart E V (Opens.inclusion hUV a) (cxActualNativeSmoothExterior E V w).val z :=
        cx_open_relative_native_chart_readout_eq E M hUV a _ z hz
      _ = cxActualChartSignedExterior E V B (Opens.inclusion hUV a) w.val z :=
        cx_actual_smooth_exterior_true_chart E V B (Opens.inclusion hUV a) w z
          (cx_open_relative_chart_target_subset E M hUV a hz)
      _ = _ := (cx_actual_open_matched_signed_exterior E B _ _ (chartAt E a).open_target
        (fun y hy => cx_open_relative_native_chart_readout_eq E M hUV a w.val y hy) hz).symm
  exact (hq _ (fun a z hz => cx_actual_smooth_exterior_true_chart E U B a f z hz)).trans
    (hq g hg).symm

end MatchedAtlas

#print axioms cx_actual_open_matched_table_fderiv
#print axioms cx_open_subtype_true_coeff_table_fderiv
#print axioms cx_open_relative_true_coeff_table_fderiv
#print axioms cx_actual_open_matched_signed_exterior
#print axioms cx_actual_native_d_to_open
#print axioms cx_actual_native_d_open_restrict

end CannasHarness.Chapter14ActualComplexification
