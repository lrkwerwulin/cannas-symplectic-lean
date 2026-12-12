import CannasHarness.Chapter28OriginalCircleExactlyTwoPoles

/-! Canonical ORIGINAL orbit quotient identification with the actual
moment interval. This is a homeomorphism on the orbit BASE with the
inherited native quotient topology, not a global smooth comparison of
the original surface with the interval-reduction surface. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalOrbitInterval
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OriginalCircleOrbitQuotient
open CannasHarness.Chapter28OriginalCircleGlobalSingleOrbits
open CannasHarness.Chapter28OriginalCircleExactlyTwoPoles
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The interval-valued ORIGINAL moment on the actual original orbit
quotient, not a newly installed quotient-by-moment topology. -/
def originalOrbitMomentToInterval
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ) (a b : ℝ)
    (hB : ∀ q : M, a ≤ μ q generatorModel ∧ μ q generatorModel ≤ b)
    (x : ActualCircleOrbitSpace ψ) : Icc a b :=
  ⟨originalMomentOrbitHeight ψ η μ hm x,by
    obtain ⟨q,rfl⟩ := actualCircleOrbitProjection_surjective ψ x
    exact hB q⟩

/-- The ACTUAL inherited original orbit quotient is canonically
homeomorphic to the literal image interval by the ORIGINAL moment.
Only raw original inputs and specified true image bounds/range are used;
the next theorem constructs those bounds/range from raw inputs too. -/
def originalOrbitIntervalHomeomorph
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (a b : ℝ)
    (hB : ∀ q : M, a ≤ μ q generatorModel ∧ μ q generatorModel ≤ b)
    (hR : Set.range (fun q ↦ μ q generatorModel) = Icc a b) :
    ActualCircleOrbitSpace ψ ≃ₜ Icc a b := by
  let f := originalOrbitMomentToInterval ψ η μ hm a b hB
  have hi : Function.Injective f := by
    intro x y he
    exact originalMomentOrbitHeight_injective ψ η μ hm hη hEff (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro t
    have ht : t.val ∈ Set.range (fun q ↦ μ q generatorModel) := by rw [hR];exact t.property
    obtain ⟨q,hq⟩ := ht
    exact ⟨actualCircleOrbitProjection ψ q,Subtype.ext hq⟩
  have hc : Continuous f :=
    (continuous_actualOrbitHeight ψ (fun q ↦ μ q generatorModel)
      (originalMomentInvariant ψ η μ hm) (scalar_moment_contMDiff ψ η μ hm).continuous).subtype_mk _
  exact (Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap

@[simp] theorem originalOrbitIntervalHomeomorph_projection
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (a b : ℝ)
    (hB : ∀ q : M, a ≤ μ q generatorModel ∧ μ q generatorModel ≤ b)
    (hR : Set.range (fun q ↦ μ q generatorModel) = Icc a b) (q : M) :
    (originalOrbitIntervalHomeomorph ψ η μ hm hη hEff a b hB hR
      (actualCircleOrbitProjection ψ q)).val = μ q generatorModel := rfl

/-- The full original topological orbit-base package and EXACT two fixed
points follow from RAW original hypotheses. No interval, poles,
connected-fiber or globally injective moment is assumed. -/
theorem exists_original_orbit_interval_homeomorph
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) :
    ∃ (a b : ℝ) (pMin pMax : M), a < b ∧ pMin ≠ pMax ∧
      μ pMin generatorModel = a ∧ μ pMax generatorModel = b ∧
      {q : M | ∀ u : Circle, ψ.action u q = q} = {pMin,pMax} ∧
      ∃ e : ActualCircleOrbitSpace ψ ≃ₜ Icc a b,
        ∀ q : M, (e (actualCircleOrbitProjection ψ q)).val = μ q generatorModel := by
  obtain ⟨a,b,pMin,pMax,hab,hne,hMin,hMax,hB,hR,_hpMin,_hpMax,hF⟩ :=
    original_exactly_two_fixed_points ψ η μ hm hη hEff
  exact ⟨a,b,pMin,pMax,hab,hne,hMin,hMax,hF,
    originalOrbitIntervalHomeomorph ψ η μ hm hη hEff a b hB hR,fun _ ↦ rfl⟩

end CannasHarness.Chapter28OriginalOrbitInterval
