import CannasHarness.Chapter14ActualBaseChangeAltMatrix
import CannasHarness.Chapter14ActualComplexAtlasSmoothCoefficients

/-!
# Smooth coefficient transport on the same genuine complex overlap

The actual transition is the given pair of complex charts. Its real
Fréchet derivative is smooth on its actual overlap source. The native
coordinate representations of one and the same form are related by the
literal scalar extension of that derivative and its explicit basis matrix.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "G" => cxActualAtlasOverlap E M

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_overlap_symm (a b : M) : (G a b).symm = G b a :=
  OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm _ _

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_overlap_source_coordinates (a b : M) :
    (G a b).source = (chartAt E a).target ∩ (chartAt E a).symm ⁻¹' (chartAt E b).source :=
  OpenPartialHomeomorph.trans_source _ _

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_overlap_target_coordinates (a b : M) :
    (G a b).target = (chartAt E b).target ∩ (chartAt E b).symm ⁻¹' (chartAt E a).source :=
  OpenPartialHomeomorph.trans_target _ _

variable [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_actual_overlap_real_contDiffOn (a b : M) :
    ContDiffOn ℝ ∞ (G a b : E → E) (G a b).source :=
  (cx_actual_overlap_complex_smooth_on E M ∞ a b).restrict_scalars ℝ

theorem cx_actual_overlap_real_fderiv_contDiffOn (a b : M) :
    ContDiffOn ℝ ∞ (fderiv ℝ (G a b : E → E)) (G a b).source :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen (G a b).open_source).mp
    (cx_actual_overlap_real_contDiffOn E M a b)).2

theorem cx_actual_overlap_native_form_equation {k : ℕ} (a b : M)
    (w : cxNativeAltField E M k) (y : E) (hy : y ∈ (G a b).source) :
    cxActualAtlasFormInChart E M a w y =
      cxAltRealPull (fderiv ℝ (G a b : E → E) y).toLinearMap
        (cxActualAtlasFormInChart E M b w (G a b y)) := by
  let e := chartAt E a
  let c := chartAt E b
  let x := e.symm y
  have hyt : y ∈ e.target := hy.1
  have ha : x ∈ e.source := e.map_target hyt
  have hb : x ∈ c.source := hy.2
  have hyx : e x = y := e.right_inv hyt
  have hx : c.symm (G a b y) = x := c.left_inv hb
  change cxNativeAtlasCoordinates E M a x (w x) =
    cxAltRealPull (fderiv ℝ (G a b : E → E) y).toLinearMap
      (cxNativeAtlasCoordinates E M b (c.symm (G a b y)) (w (c.symm (G a b y))))
  rw [hx]
  have h := cx_native_atlas_coordinates_overlap E M a b x ha hb (w x)
  change cxNativeAtlasCoordinates E M a x (w x) =
    cxAltRealPull (fderiv ℝ (G a b : E → E) (e x)).toLinearMap
      (cxNativeAtlasCoordinates E M b x (w x)) at h
  rwa [hyx] at h

variable {κ : Type*} [Fintype κ]

theorem cx_actual_overlap_native_coefficients_equation (v : Basis κ ℝ E)
    {k : ℕ} (a b : M) (w : cxNativeAltField E M k) (y : E) (hy : y ∈ (G a b).source)
    (u : Fin k → κ) :
    cxActualAltCoeff (v.baseChange ℂ) (cxActualAtlasFormInChart E M a w y) u =
      ∑ t : Fin k → κ,
        cxActualAltCoeff (v.baseChange ℂ) (cxActualAtlasFormInChart E M b w (G a b y)) t *
          cxAltBaseChangeMatrix v (fderiv ℝ (G a b : E → E) y) u t := by
  rw [cx_actual_overlap_native_form_equation E M a b w y hy]
  exact cx_alt_base_change_pull_eval v _ _ u

variable [FiniteDimensional ℝ E]

theorem cx_actual_overlap_native_matrix_smooth (v : Basis κ ℝ E) (a b : M) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun y (u t : Fin k → κ) =>
      cxAltBaseChangeMatrix v (fderiv ℝ (G a b : E → E) y) u t) (G a b).source :=
  cx_alt_base_change_matrix_smooth v _ (cx_actual_overlap_real_fderiv_contDiffOn E M a b) k

theorem cx_actual_overlap_native_coefficients_transport (v : Basis κ ℝ E) {k : ℕ}
    (a b : M) (w : cxNativeAltField E M k) {s : Set E} (hs : s ⊆ (G a b).source)
    (hw : ContDiffOn ℝ ∞
      (fun y => cxActualAltCoeff (v.baseChange ℂ) (cxActualAtlasFormInChart E M b w y))
      ((G a b : E → E) '' s)) :
    ContDiffOn ℝ ∞
      (fun y => cxActualAltCoeff (v.baseChange ℂ) (cxActualAtlasFormInChart E M a w y)) s := by
  let g := G a b
  have hg := (cx_actual_overlap_real_contDiffOn E M a b).mono hs
  have h := hw.comp hg (s.mapsTo_image (g : E → E))
  have hD := (cx_actual_overlap_real_fderiv_contDiffOn E M a b).mono hs
  apply contDiffOn_pi.mpr
  intro u
  have hsum : ContDiffOn ℝ ∞ (fun y => ∑ t : Fin k → κ,
      cxActualAltCoeff (v.baseChange ℂ) (cxActualAtlasFormInChart E M b w (g y)) t *
        cxAltBaseChangeMatrix v (fderiv ℝ (g : E → E) y) u t) s :=
    ContDiffOn.sum (fun t _ => (contDiffOn_pi.mp h t).mul
      (cx_alt_base_change_matrix_entry_smooth v _ hD u t))
  exact hsum.congr (fun y hy => cx_actual_overlap_native_coefficients_equation E M v a b w y (hs hy) u)

end

#print axioms cx_actual_overlap_symm
#print axioms cx_actual_overlap_source_coordinates
#print axioms cx_actual_overlap_target_coordinates
#print axioms cx_actual_overlap_real_contDiffOn
#print axioms cx_actual_overlap_real_fderiv_contDiffOn
#print axioms cx_actual_overlap_native_form_equation
#print axioms cx_actual_overlap_native_coefficients_equation
#print axioms cx_actual_overlap_native_matrix_smooth
#print axioms cx_actual_overlap_native_coefficients_transport

end CannasHarness.Chapter14ActualComplexification
