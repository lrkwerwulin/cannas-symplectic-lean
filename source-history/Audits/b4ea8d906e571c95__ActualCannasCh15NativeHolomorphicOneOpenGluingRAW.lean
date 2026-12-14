import CannasHarness.Chapter15ActualHolomorphicOneOpenSheafAxioms

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ChartedSpace TopologicalSpace
open scoped ContDiff Manifold
open CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {ι : Type*}

theorem actualCannasHolomorphicOneUniqueOpenGlueRAW (U : ι → Opens M)
    (hc : ∀ x : M, ∃ i, x ∈ U i)
    (w : (i : ι) → cxActualNativeDolbeaultCycles E (U i) 1 0)
    (hw : ∀ i j,
      cxActualNativeDolbeaultH10CyclePullback E (U i ⊓ U j : Opens M) E (U i)
        (Opens.inclusion (inf_le_left : U i ⊓ U j ≤ U i)) (contMDiff_inclusion inf_le_left) (w i) =
      cxActualNativeDolbeaultH10CyclePullback E (U i ⊓ U j : Opens M) E (U j)
        (Opens.inclusion (inf_le_right : U i ⊓ U j ≤ U j)) (contMDiff_inclusion inf_le_right) (w j)) :
    ∃! u : cxActualNativeDolbeaultCycles E M 1 0, ∀ i,
      cxActualNativeDolbeaultH10CyclePullback E (U i) E M (Subtype.val : U i → M)
        contMDiff_subtype_val u = w i :=
  cx_actual_native_holomorphic_one_open_cover_unique_glue E M U hc w hw

end

#print axioms actualCannasHolomorphicOneUniqueOpenGlueRAW
#print axioms CannasHarness.Chapter14ActualComplexification.cx_open_relative_native_mfderiv_id
#print axioms CannasHarness.Chapter14ActualComplexification.cx_actual_open_cover_glue_field_smooth
#print axioms CannasHarness.Chapter14ActualComplexification.cx_actual_native_holomorphic_one_open_restrict_comp
