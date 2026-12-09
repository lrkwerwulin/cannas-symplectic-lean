import CannasHarness.CodexAIGCUnnumbered06

/-! §6.1, printed p.35 / PDF p.43 b008–b014: actual isotopy
generator, and the global time-dependent existence/uniqueness statements. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual two-time formula on a global isotopy, evaluated at the
inverse image of the test point for the fixed time t. -/
def isotopyTimeDependentGenerator (ρ : Isotopy E M) :
    TimeDependentTangentField (E := E) (M := M) :=
  fun t p ↦ mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
    (fun s : ℝ ↦ ρ.atTime s ((ρ.atTime t).symm p)) t (1 : ℝ)

/-- The exact time-dependent ODE on all real times, on original curves. -/
def IsGlobalTimeDependentFlow (ρ : Isotopy E M)
    (V : TimeDependentTangentField (E := E) (M := M)) : Prop :=
  ∀ p : M, SolvesTimeDependentTangentFieldOn V univ (fun t ↦ ρ.atTime t p)

theorem isotopyTimeDependentGenerator_solves (ρ : Isotopy E M) :
    IsGlobalTimeDependentFlow ρ (isotopyTimeDependentGenerator ρ) := by
  intro p t _
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun s : ℝ ↦ ρ.atTime s p) :=
    ρ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hs.mdifferentiableAt (by simp), ?_⟩
  unfold isotopyTimeDependentGenerator
  rw [(ρ.atTime t).symm_apply_apply p]

theorem isotopyTimeDependentGenerator_unique (ρ : Isotopy E M)
    (V : TimeDependentTangentField (E := E) (M := M))
    (hV : IsGlobalTimeDependentFlow ρ V) :
    isotopyTimeDependentGenerator ρ = V := by
  funext t p
  have h := (hV ((ρ.atTime t).symm p) t (mem_univ t)).2
  change isotopyTimeDependentGenerator ρ t p = V t (ρ.atTime t ((ρ.atTime t).symm p)) at h
  rwa [(ρ.atTime t).apply_symm_apply p] at h

/-- On the noncompact branch compact support is uniform on each compact
time interval, not merely pointwise in time. This includes a common support. -/
def IsUniformlyCompactlySupportedTimeField
    (V : TimeDependentTangentField (E := E) (M := M)) : Prop :=
  ∀ a b : ℝ, ∃ K : Set M, IsCompact K ∧
    ∀ t ∈ Icc a b, ∀ p ∉ K, V t p = 0

/-- The original global existence assertion with its precise support
hypothesis. This definition names a claim; it does not assert its proof. -/
def globalTimeDependentIsotopyStatement
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (V : TimeDependentTangentField (E := E) (M := M)) : Prop :=
  IsSmoothTimeDependentTangentField V →
    (IsCompact (univ : Set M) ∨ IsUniformlyCompactlySupportedTimeField V) →
    ∃! ρ : Isotopy E M, IsGlobalTimeDependentFlow ρ V

/-- The compact two-way unique correspondence for the actual flow relation. -/
def compactIsotopyTimeFieldCorrespondenceStatement
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [CompactSpace M] : Prop :=
  (∀ V : TimeDependentTangentField (E := E) (M := M),
    IsSmoothTimeDependentTangentField V → ∃! ρ : Isotopy E M, IsGlobalTimeDependentFlow ρ V) ∧
  (∀ ρ : Isotopy E M, ∃! V : TimeDependentTangentField (E := E) (M := M),
    IsSmoothTimeDependentTangentField V ∧ IsGlobalTimeDependentFlow ρ V)

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.isotopyTimeDependentGenerator_solves
#print axioms CannasHarness.Smooth.isotopyTimeDependentGenerator_unique
#print axioms CannasHarness.Smooth.globalTimeDependentIsotopyStatement
#print axioms CannasHarness.Smooth.compactIsotopyTimeFieldCorrespondenceStatement
#print axioms CannasHarness.Smooth.isotopyTimeDependentGenerator
#print axioms CannasHarness.Smooth.IsGlobalTimeDependentFlow
#print axioms CannasHarness.Smooth.IsUniformlyCompactlySupportedTimeField
