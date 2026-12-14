import CannasHarness.Chapter15ActualHolomorphicPCoefficientCriterion
import CannasHarness.Chapter15ActualHolomorphicPOpenCoverGlue

/-!
# The actual (p,0) kernels are exactly the genuine holomorphic coefficient fields

The type is already the original native (p,0) carrier. Vanishing of
its true outgoing bar-partial is tested in actual charts by genuine
complex differentiability of its fixed chart coefficients. No sheaf
or higher cohomology statement is needed.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1420000
noncomputable section

open Set Filter ChartedSpace Module TopologicalSpace
open scoped ContDiff Manifold TensorProduct Topology
namespace CannasHarness.Chapter14ActualComplexification

section Criterion
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ] {p : ℕ}

theorem cx_actual_native_p_zero_bar_chart_zero_iff_holomorphic_coeff_at
    (B : Basis κ ℂ (Cx E)) (w : cxActualNativeSmoothBidegree E M p 0)
    (a : M) (z : E) (hz : z ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M p 0 w).val z = 0 ↔
      ∀ t : Fin p → κ,
        DifferentiableAt ℂ (fun y => cxActualAtlasFormInChart E M a w.val y (fun i => B (t i))) z := by
  let W : E → ActualAlt (Fin p) (Cx E) := cxActualAtlasFormInChart E M a w.val
  have hd : DifferentiableAt ℝ (fun y => cxActualAltCoeff B (W y)) z :=
    cx_actual_native_chart_table_differentiable E M B a w.val w.property.1 hz
  have ht : ∀ᶠ y in 𝓝 z, W y ∈ cxNativeExactGrade E (cxAtlasModelJ E) (Fin.last p) :=
    eventually_of_mem ((chartAt E a).open_target.mem_nhds hz)
      (fun _ hy => cx_actual_type_section_in_chart_model_grade E M (Fin.last p) a w hy)
  have H := cx_actual_native_typed_exterior_projected_chart E M B (Fin.last p).castSucc a w z hz
  change cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M p 0 w).val z =
    cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) (Fin.last p).castSucc
      (cxActualLocalSignedExterior B W z) at H
  have hneg := cx_actual_local_positive_p_bar_zero_iff_negative_slot E (p := p) B W z hd ht
  have hcr := cx_actual_p_negative_deriv_slot_iff_CR E (p := p) B W z hd
  dsimp only at hneg hcr
  rw [H, hneg, hcr]
  have hR (t : Fin p → κ) :
      DifferentiableAt ℝ (fun y => W y (fun i => B (t i))) z :=
    ((w.property.1 a (fun i => B (t i))).contDiffAt
      ((chartAt E a).open_target.mem_nhds hz)).differentiableAt (by simp)
  constructor
  · intro h t
    exact (cx_actual_native_scalar_differentiable_iff_CR (hR t)).mpr (h t)
  · intro h t
    exact (cx_actual_native_scalar_differentiable_iff_CR (hR t)).mp (h t)

theorem cx_actual_native_p_zero_bar_zero_iff_holomorphic_chart_coeff
    (B : Basis κ ℂ (Cx E)) (w : cxActualNativeSmoothBidegree E M p 0) :
    cxActualNativeDolbeaultDifferential E M p 0 w = 0 ↔
      ∀ (a : M) (t : Fin p → κ),
        DifferentiableOn ℂ (fun y => cxActualAtlasFormInChart E M a w.val y (fun i => B (t i)))
          (chartAt E a).target := by
  constructor
  · intro h a t z hz
    have H : cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M p 0 w).val z = 0 := by
      rw [h]
      change cxActualNativeChartReadLinear E M a z (0 : cxNativeAltField E M (p+1)) = 0
      exact map_zero _
    exact DifferentiableAt.differentiableWithinAt
      ((cx_actual_native_p_zero_bar_chart_zero_iff_holomorphic_coeff_at E M B w a z hz).mp H t)
  · intro h
    apply Subtype.ext
    funext x
    let a := chartAt E x
    have hx : x ∈ a.source := mem_chart_source E x
    have hz : a x ∈ a.target := a.map_source hx
    have H := (cx_actual_native_p_zero_bar_chart_zero_iff_holomorphic_coeff_at E M B w x (a x) hz).mpr
      (fun t => (h x t (a x) hz).differentiableAt (a.open_target.mem_nhds hz))
    change cxNativeAtlasCoordinates E M x (a.symm (a x))
      ((cxActualNativeDolbeaultDifferential E M p 0 w).val (a.symm (a x))) = 0 at H
    rw [a.left_inv hx] at H
    apply cx_actual_native_alt_chart_coordinates_injective E M (p+1) x x hx
    change cxNativeAtlasCoordinates E M x x ((cxActualNativeDolbeaultDifferential E M p 0 w).val x) =
      cxAltRealPull (cxRealChartDInv E M x x).toLinearMap 0
    rw [map_zero]
    exact H


/-- Literal holomorphic chart coefficient data glue, not just an abstract
kernel witness. Both outputs name the original smooth typed field. -/
theorem cx_actual_native_holomorphic_p_coefficients_unique_glue {ι : Type*}
    (B : Basis κ ℂ (Cx E)) (U : ι → Opens M) (hc : ∀ x : M, ∃ i, x ∈ U i)
    (w : (i : ι) → cxActualNativeSmoothBidegree E (U i) p 0)
    (hHol : ∀ (i : ι) (a : U i) (t : Fin p → κ),
      DifferentiableOn ℂ (fun y => cxActualAtlasFormInChart E (U i) a (w i).val y (fun j => B (t j)))
        (chartAt E a).target)
    (hw : cxActualOpenCoverFieldCompatible E M U (fun i => (w i).val)) :
    ∃! g : cxActualNativeSmoothBidegree E M p 0,
      (∀ (a : M) (t : Fin p → κ),
        DifferentiableOn ℂ (fun y => cxActualAtlasFormInChart E M a g.val y (fun j => B (t j)))
          (chartAt E a).target) ∧
      ∀ (i : ι) (x : U i), g.val x.val = (w i).val x := by
  let fs (i : ι) : cxActualNativeHolomorphicPSections E (U i) p :=
    ⟨w i, (cx_actual_native_p_zero_bar_zero_iff_holomorphic_chart_coeff E (U i) B (w i)).mpr (hHol i)⟩
  have H := (cx_actual_native_holomorphic_p_cover_compatible_iff E M p U fs).mpr hw
  obtain ⟨g,hg,huni⟩ := cx_actual_native_holomorphic_p_open_cover_unique_glue E M p U hc fs H
  refine ⟨g.val,⟨(cx_actual_native_p_zero_bar_zero_iff_holomorphic_chart_coeff E M B g.val).mp
        g.property, ?_⟩, ?_⟩
  · intro i x
    exact congrArg (fun u : cxActualNativeHolomorphicPSections E (U i) p => u.val.val x) (hg i)
  · intro f hf
    let u : cxActualNativeHolomorphicPSections E M p :=
      ⟨f, (cx_actual_native_p_zero_bar_zero_iff_holomorphic_chart_coeff E M B f).mpr hf.1⟩
    have hu (i : ι) : cxActualNativeHolomorphicPToOpen E M p (U i) u = fs i :=
      Subtype.ext (Subtype.ext (funext (hf.2 i)))
    exact congrArg Subtype.val (huni u hu)

end Criterion

#print axioms cx_actual_native_p_zero_bar_chart_zero_iff_holomorphic_coeff_at
#print axioms cx_actual_native_p_zero_bar_zero_iff_holomorphic_chart_coeff
#print axioms cx_actual_native_holomorphic_p_coefficients_unique_glue

end CannasHarness.Chapter14ActualComplexification
