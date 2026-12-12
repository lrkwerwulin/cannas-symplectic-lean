import CannasHarness.Chapter06ActualNativeIsotopyGenerator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section

open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def IsOriginalIsotopyTimeSolution (ρ : Isotopy E M) (V : ActualTimeField E M) : Prop :=
  ∀ x : M, ∀ t : ℝ, MDifferentiableAt IR IE (fun s => ρ.atTime s x) t ∧
    mfderiv IR IE (fun s => ρ.atTime s x) t (1:ℝ)=V t (ρ.atTime t x)

theorem actualNativeIsotopyGenerator_solves (ρ : Isotopy E M) :
    IsOriginalIsotopyTimeSolution ρ (actualNativeIsotopyGenerator ρ) := by
  intro x t
  have ht : ContMDiff IR IE ∞ (fun s : ℝ => ρ.atTime s x) :=
    ρ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨ht.mdifferentiableAt (by simp),?_⟩
  unfold actualNativeIsotopyGenerator
  rw [(ρ.atTime t).symm_apply_apply x]

theorem actualNativeIsotopyGenerator_unique (ρ : Isotopy E M) (V : ActualTimeField E M)
    (h : IsOriginalIsotopyTimeSolution ρ V) :
    actualNativeIsotopyGenerator ρ=V := by
  funext t x
  have h₁ := (h ((ρ.atTime t).symm x) t).2
  change actualNativeIsotopyGenerator ρ t x=V t (ρ.atTime t ((ρ.atTime t).symm x)) at h₁
  rwa [(ρ.atTime t).apply_symm_apply x] at h₁

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E] [CompactSpace M]

private theorem compact_original_isotopy_exists_unique
    (V : ActualTimeField E M) (h : SmoothTimeFieldInCharts V) :
    ∃! ρ : Isotopy E M, IsOriginalIsotopyTimeSolution ρ V :=
  original_global_time_dependent_isotopy V h (Or.inl isCompact_univ)

/-- The original compact relationship is a genuine bijection with honest chart-smooth fields. -/
def compactNativeIsotopyTimeEquiv :
    Isotopy E M ≃ {V : ActualTimeField E M // SmoothTimeFieldInCharts V} := by
  classical
  let make : (V : {V : ActualTimeField E M // SmoothTimeFieldInCharts V})→Isotopy E M :=
    fun V => Classical.choose (compact_original_isotopy_exists_unique V.1 V.2)
  have hMake (V : {V : ActualTimeField E M // SmoothTimeFieldInCharts V}) :
      IsOriginalIsotopyTimeSolution (make V) V.1 ∧
        ∀ ρ, IsOriginalIsotopyTimeSolution ρ V.1 → ρ=make V :=
    Classical.choose_spec (compact_original_isotopy_exists_unique V.1 V.2)
  let gen : Isotopy E M → {V : ActualTimeField E M // SmoothTimeFieldInCharts V} :=
    fun ρ => ⟨actualNativeIsotopyGenerator ρ,actualNativeIsotopyGenerator_smooth_in_charts ρ⟩
  refine ⟨gen,make,?_,?_⟩
  · intro ρ
    exact ((hMake (gen ρ)).2 ρ (actualNativeIsotopyGenerator_solves ρ)).symm
  · intro V
    exact Subtype.ext (actualNativeIsotopyGenerator_unique (make V) V.1 (hMake V).1)

theorem compactNativeIsotopyTimeEquiv_apply (ρ : Isotopy E M) :
    (compactNativeIsotopyTimeEquiv ρ).1=actualNativeIsotopyGenerator ρ := rfl

theorem compactNativeIsotopyTimeEquiv_symm_solves
    (V : {V : ActualTimeField E M // SmoothTimeFieldInCharts V}) :
    IsOriginalIsotopyTimeSolution (compactNativeIsotopyTimeEquiv.symm V) V.1 :=
  (Classical.choose_spec (compact_original_isotopy_exists_unique V.1 V.2)).1

#print axioms compactNativeIsotopyTimeEquiv
#print axioms compactNativeIsotopyTimeEquiv_symm_solves
end CannasHarness.Smooth.Ch06ActualTimeFlow
