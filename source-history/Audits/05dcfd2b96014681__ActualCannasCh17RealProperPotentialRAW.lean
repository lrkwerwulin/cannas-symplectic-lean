import CannasHarness.Chapter17ActualNativeSteinPotentialRestriction

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ChartedSpace Set Function
open scoped ContDiff Manifold
open CannasHarness.Chapter14ActualComplexification
open CannasHarness.Chapter17ActualKahlerGlobal
open CannasHarness.Ch17ActualKahlerProduct
open CannasHarness.Ch17ActualAnalyticPullback

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
    {S : Set M} [ChartedSpace F S] [IsManifold 𝓘(ℂ,F) ω S]
local instance : IsManifold 𝓘(ℂ,F) ∞ S := IsManifold.of_le le_top

theorem actualNativeRealProperPotentialRestrictionRAW
    (K : NativeKahlerTensor E M) (hι : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ω (Subtype.val : S → M))
    (hinj : ∀ x : S, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) (Subtype.val : S → M) x : F →L[ℂ] E))
    (hc : IsClosed S) (ρ : cxNativeRealPotential E M) :
    letI : IsManifold 𝓘(ℂ,E) ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerGeneralEleven K =
      (Complex.I / 2) • cxActualNativePartialLinear E M (0 : Fin 2)
        (cxActualNativeDolbeaultDifferential E M 0 0 (cxNativeRealPotentialAsZero E M ρ)) →
    (∀ s : Set ℝ, IsCompact s → IsCompact (ρ.val ⁻¹' s)) →
    let ρS := cxNativeRealPotentialPullback F S E M Subtype.val hι ρ
    let L := originalComplexSubmanifoldKahler K hι hinj
    (∀ s : Set ℝ, IsCompact s → IsCompact (ρS.val ⁻¹' s)) ∧
      (cxKahlerGeneralEleven L =
        (Complex.I / 2) • cxActualNativePartialLinear F S (0 : Fin 2)
          (cxActualNativeDolbeaultDifferential F S 0 0 (cxNativeRealPotentialAsZero F S ρS))) ∧
      cxKahlerGeneralClass L = 0 := by
  letI : IsManifold 𝓘(ℂ,E) ∞ M := cx_kahler_general_analytic_smooth K
  intro hρ hp ρS L
  have hh := cx_kahler_closed_submanifold_restrict_proper_potential K hι hinj hc ρ hρ hp
  exact ⟨hh.2.1,hh.2.2,cx_kahler_global_potential_class_zero L ρS hh.2.2⟩

end

#print axioms actualNativeRealProperPotentialRestrictionRAW
#print axioms CannasHarness.Chapter17ActualKahlerGlobal.cx_native_kahler_potential_d_closed
#print axioms CannasHarness.Chapter17ActualKahlerGlobal.cx_native_kahler_potential_form_pullback
#print axioms CannasHarness.Chapter17ActualKahlerGlobal.cx_kahler_closed_submanifold_has_global_proper_potential
