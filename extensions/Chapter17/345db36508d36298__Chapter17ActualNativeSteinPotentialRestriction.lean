import CannasHarness.Chapter17ActualNativeComplexPotentialForm
import CannasHarness.Chapter17ActualKahlerSubmanifoldDolbeaultRestriction
import Mathlib.Topology.Maps.Proper.Basic

/-! Cannas Definition 17.4 on the same genuine native Kähler tensor.
The original compact-preimage property, not a lower-bounded exhaustion,
is preserved by restriction to a literal closed analytic submanifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section
open ChartedSpace Set Function
open scoped ContDiff Manifold

namespace CannasHarness.Chapter17ActualKahlerGlobal
open Chapter14ActualComplexification Ch17ActualKahlerProduct Ch17ActualAnalyticPullback

def cxNativePotentialCompactPreimages {M : Type*} [TopologicalSpace M] (ρ : M → ℝ) : Prop :=
  ∀ s : Set ℝ, IsCompact s → IsCompact (ρ ⁻¹' s)

theorem cx_native_potential_compact_preimages_comp {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {ρ : N → ℝ} {i : M → N}
    (hρ : cxNativePotentialCompactPreimages ρ) (hi : IsProperMap i) :
    cxNativePotentialCompactPreimages (ρ ∘ i) := by
  intro s hs
  exact hi.isCompact_preimage (hρ s hs)

section GivenTensor
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

def cxKahlerIsGlobalPotential (K : NativeKahlerTensor E M)
    (ρ : cxNativeRealPotential E M) : Prop :=
  cxKahlerGeneralEleven K = cxNativeKahlerPotentialForm E M ρ

def cxKahlerHasGlobalProperPotential (K : NativeKahlerTensor E M) : Prop :=
  ∃ ρ : cxNativeRealPotential E M,
    cxNativePotentialCompactPreimages ρ.val ∧ cxKahlerIsGlobalPotential K ρ

theorem cx_kahler_global_potential_class_zero (K : NativeKahlerTensor E M)
    (ρ : cxNativeRealPotential E M) (hρ : cxKahlerIsGlobalPotential K ρ) :
    cxKahlerGeneralClass K = 0 := by
  have h : cxKahlerGeneralCycle K = cxNativeKahlerPotentialCycle E M ρ := Subtype.ext hρ
  exact (congrArg (cxActualNativeDolbeaultClass E M 1 1) h).trans
    (cx_native_kahler_potential_class_zero E M ρ)

end GivenTensor

section LiteralSubtype
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
    {S : Set M} [ChartedSpace F S] [IsManifold 𝓘(ℂ,F) ω S]
local notation "EC" => 𝓘(ℂ,E)
local notation "FC" => 𝓘(ℂ,F)
local instance : IsManifold 𝓘(ℂ,F) ∞ S := IsManifold.of_le le_top

theorem cx_kahler_submanifold_restrict_native_potential
    (K : NativeKahlerTensor E M) (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E))
    (ρ : cxNativeRealPotential E M) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerIsGlobalPotential K ρ →
      cxKahlerIsGlobalPotential (originalComplexSubmanifoldKahler K hι hinj)
        (cxNativeRealPotentialPullback F S E M Subtype.val hι ρ) := by
  letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
  intro hρ
  let P := cxActualNativePullbackTwoType F S E M (Subtype.val : S → M) (hι.of_le le_top) (1 : Fin 3)
  exact (cx_kahler_submanifold_native_restriction K hι hinj).trans
    ((congrArg P hρ).trans (cx_native_kahler_potential_form_pullback F S E M Subtype.val hι ρ).symm)

theorem cx_kahler_closed_submanifold_restrict_proper_potential
    (K : NativeKahlerTensor E M) (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E))
    (hS : IsClosed S) (ρ : cxNativeRealPotential E M) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerIsGlobalPotential K ρ → cxNativePotentialCompactPreimages ρ.val →
      let ρS := cxNativeRealPotentialPullback F S E M Subtype.val hι ρ
      ρS.val = ρ.val ∘ Subtype.val ∧ cxNativePotentialCompactPreimages ρS.val ∧
        cxKahlerIsGlobalPotential (originalComplexSubmanifoldKahler K hι hinj) ρS := by
  letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
  intro hρ hp
  have hpS : cxNativePotentialCompactPreimages (ρ.val ∘ (Subtype.val : S → M)) :=
    cx_native_potential_compact_preimages_comp (ρ := ρ.val) (i := (Subtype.val : S → M))
      hp hS.isProperMap_subtypeVal
  exact ⟨rfl,hpS,cx_kahler_submanifold_restrict_native_potential K hι hinj ρ hρ⟩

theorem cx_kahler_closed_submanifold_has_global_proper_potential
    (K : NativeKahlerTensor E M) (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E))
    (hS : IsClosed S) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerHasGlobalProperPotential K →
      cxKahlerHasGlobalProperPotential (originalComplexSubmanifoldKahler K hι hinj) := by
  letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
  rintro ⟨ρ,hprop,hρ⟩
  exact ⟨cxNativeRealPotentialPullback F S E M Subtype.val hι ρ,
    (cx_kahler_closed_submanifold_restrict_proper_potential K hι hinj hS ρ hρ hprop).2⟩

end LiteralSubtype

#print axioms cxNativePotentialCompactPreimages
#print axioms cx_native_potential_compact_preimages_comp
#print axioms cxKahlerIsGlobalPotential
#print axioms cxKahlerHasGlobalProperPotential
#print axioms cx_kahler_global_potential_class_zero
#print axioms cx_kahler_submanifold_restrict_native_potential
#print axioms cx_kahler_closed_submanifold_restrict_proper_potential
#print axioms cx_kahler_closed_submanifold_has_global_proper_potential

end CannasHarness.Chapter17ActualKahlerGlobal
